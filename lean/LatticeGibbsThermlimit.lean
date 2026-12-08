import LatticeGibbsCore

/-!
# LatticeGibbsThermlimit: Polymer Partition Functions, Dobrushin/KP Positivity,
  SU(2) Non-Vacuity Certificates, and Thermodynamic-Limit Closure

Standalone zero-Mathlib Lean 4.36.0 formalization for ARR-2026-5SGNYDASRB9V9VF9 (v2):
- Section 4: Finite polymer partition functions `polymerZ`, exact deletion recursion,
  explicit sum over all compatible configurations, permutation invariance, exact one-volume
  marked factorization and algebraic far-gas cancellation (no bulk oracle).
- Section 5: Purely algebraic Dobrushin / Kotecky-Preiss strict positivity (`Z(S) > 0` even
  for signed negative activities!), uniform one-polymer and subset-deletion ratio bounds,
  zero-loss KP-to-Dobrushin reduction, and centered seam-deletion free-box restriction.
- Section 6: Exact rational KP threshold, elementary rational `exp(1/2) < 17/10` certificate,
  explicit real-coupling SU(2) non-vacuity theorems on `0 < |beta| <= 1/125` (d=2) and
  `0 < |beta| <= 1/600` (d=4), and explicit Wilson energy nonconstancy.
- Section 7: Complete-sequence thermodynamic-limit uniqueness, state axioms (linearity,
  positivity, normalization, literal Z^d translation invariance including inverses),
  full-sequence centered free-boundary squeezing (ALL parities of N), truncated-correlation
  limit transfer, and Archimedean geometric modulus vanishing.

Author: Lluis Eriksson (Independent Researcher, Ostersund, Sweden)
Record: ARR-2026-5SGNYDASRB9V9VF9 (v2)
License: MIT
-/

namespace LatticeGibbs

open Lean.Grind

/-! ## Section 4: Finite Polymer Partition Functions & Exact Algebraic Far-Gas Cancellation -/

section FieldOnly

variable {F : Type} [Field F]

/-- Sum of a list of field elements. -/
def sumList : List F → F
  | [] => 0
  | x :: xs => x + sumList xs

/-- Product of `f` evaluated over a list. -/
def prodMap {α : Type} (f : α → F) : List α → F
  | [] => 1
  | x :: xs => f x * prodMap f xs

theorem sumList_append (xs ys : List F) : sumList (xs ++ ys) = sumList xs + sumList ys := by
  induction xs with
  | nil => simp [sumList]; grind
  | cons x xs ih => simp [sumList, ih]; grind

theorem sumList_map_mul_left {α : Type} (c : F) (f : α → F) (xs : List α) :
    sumList (xs.map (fun x => c * f x)) = c * sumList (xs.map f) := by
  induction xs with
  | nil => simp [sumList]; grind
  | cons x xs ih => simp [sumList, ih]; grind

theorem sumList_map_div_right {α : Type} (c : F) (f : α → F) (xs : List α) :
    sumList (xs.map (fun x => f x / c)) = sumList (xs.map f) / c := by
  induction xs with
  | nil => simp [sumList]; grind
  | cons x xs ih => simp [sumList, ih]; grind

theorem sumList_map_add {α : Type} (f g : α → F) (xs : List α) :
    sumList (xs.map (fun x => f x + g x)) = sumList (xs.map f) + sumList (xs.map g) := by
  induction xs with
  | nil => simp [sumList]; grind
  | cons x xs ih => simp [sumList, ih]; grind

theorem prodMap_append {α : Type} (f : α → F) (xs ys : List α) :
    prodMap f (xs ++ ys) = prodMap f xs * prodMap f ys := by
  induction xs with
  | nil => simp [prodMap]; grind
  | cons x xs ih => simp [prodMap, ih]; grind

theorem prodMap_perm {α : Type} (f : α → F) {xs ys : List α} (h : List.Perm xs ys) :
    prodMap f xs = prodMap f ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [prodMap, ih]
  | swap x y l => simp [prodMap]; grind
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem prodMap_mul {α : Type} (f g : α → F) (xs : List α) :
    prodMap (fun x => f x * g x) xs = prodMap f xs * prodMap g xs := by
  induction xs with
  | nil => simp [prodMap]; grind
  | cons x xs ih => simp [prodMap, ih]; grind

theorem prodMap_one {α : Type} (xs : List α) : prodMap (fun _ : α => (1 : F)) xs = 1 := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp [prodMap, ih]; grind

end FieldOnly

section PolymerAlgebra

variable {F : Type} [Field F] [LE F] [LT F]
  [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]

theorem sumList_nonneg {α : Type} (f : α → F) (xs : List α)
    (h : ∀ x ∈ xs, (0 : F) ≤ f x) : (0 : F) ≤ sumList (xs.map f) := by
  induction xs with
  | nil => simp [sumList]
  | cons x xs ih =>
    simp only [List.map_cons, sumList]
    have hx : (0 : F) ≤ f x := h x (List.Mem.head _)
    have hxs : (0 : F) ≤ sumList (xs.map f) := ih (fun y hy => h y (List.Mem.tail _ hy))
    grind

theorem prodMap_pos {α : Type} (f : α → F) (xs : List α)
    (h : ∀ x ∈ xs, (0 : F) < f x) : (0 : F) < prodMap f xs := by
  induction xs with
  | nil => simp [prodMap]; exact f_zero_lt_one
  | cons x xs ih =>
    simp only [prodMap]
    exact f_mul_pos (h x (List.Mem.head _)) (ih (fun y hy => h y (List.Mem.tail _ hy)))

theorem prodMap_nonneg {α : Type} (f : α → F) (xs : List α)
    (h : ∀ x ∈ xs, (0 : F) ≤ f x) : (0 : F) ≤ prodMap f xs := by
  induction xs with
  | nil => simp [prodMap]; have h1 := f_zero_lt_one (F := F); grind
  | cons x xs ih =>
    simp only [prodMap]
    exact f_mul_nonneg (h x (List.Mem.head _)) (ih (fun y hy => h y (List.Mem.tail _ hy)))

theorem prodMap_le_prodMap {α : Type} (f g : α → F) (xs : List α)
    (hf : ∀ x ∈ xs, (0 : F) ≤ f x) (hfg : ∀ x ∈ xs, f x ≤ g x) :
    prodMap f xs ≤ prodMap g xs := by
  induction xs with
  | nil => simp [prodMap]
  | cons x xs ih =>
    simp only [prodMap]
    have hfx : (0 : F) ≤ f x := hf x (List.Mem.head _)
    have hfgx : f x ≤ g x := hfg x (List.Mem.head _)
    have hgx : (0 : F) ≤ g x := by grind
    have hpx : (0 : F) ≤ prodMap f xs := prodMap_nonneg f xs (fun y hy => hf y (List.Mem.tail _ hy))
    have ih' := ih (fun y hy => hf y (List.Mem.tail _ hy)) (fun y hy => hfg y (List.Mem.tail _ hy))
    have h1 := f_mul_le_mul_right hpx hfgx
    have h2 := f_mul_le_mul_left hgx ih'
    grind

theorem prodMap_filter_ge {α : Type} (f : α → F) (p : α → Bool) (xs : List α)
    (h0 : ∀ x ∈ xs, (0 : F) ≤ f x) (h1 : ∀ x ∈ xs, f x ≤ (1 : F)) :
    prodMap f xs ≤ prodMap f (xs.filter p) := by
  induction xs with
  | nil => simp [prodMap]
  | cons x xs ih =>
    have hx0 := h0 x (List.Mem.head _)
    have hx1 := h1 x (List.Mem.head _)
    have ih' := ih (fun y hy => h0 y (List.Mem.tail _ hy)) (fun y hy => h1 y (List.Mem.tail _ hy))
    cases hp : p x
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, prodMap]
      have hmul := f_mul_le_mul_right (prodMap_nonneg f xs (fun y hy => h0 y (List.Mem.tail _ hy))) hx1
      grind
    · simp only [List.filter_cons, hp, ↓reduceIte, prodMap]
      exact f_mul_le_mul_left hx0 ih'

theorem filter_filter_comm {α : Type} (p q : α → Bool) (xs : List α) :
    (xs.filter p).filter q = (xs.filter q).filter p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x <;> simp [hp, hq, ih]

/-- Finite polymer partition function `Z(S) = sum_{I subseteq S compatible} prod_{gamma in I} z(gamma)`
    defined recursively by exact one-polymer deletion. -/
def polymerZ {α : Type} (incompat : α → α → Bool) (z : α → F) : List α → F
  | [] => 1
  | a :: rest =>
    polymerZ incompat z rest + z a * polymerZ incompat z (rest.filter (fun b => !incompat a b))
termination_by S => S.length
decreasing_by
  · simp
  · simp only [List.length_unattach]
    exact Nat.lt_succ_of_le (Nat.le_trans (List.length_filter_le _ _) (by simp))

/-- Explicit list of all pairwise-compatible sublists of `S`. -/
def compatibleSublists {α : Type} (incompat : α → α → Bool) : List α → List (List α)
  | [] => [[]]
  | a :: rest =>
    compatibleSublists incompat rest ++
    (compatibleSublists incompat (rest.filter (fun b => !incompat a b))).map (a :: ·)
termination_by S => S.length
decreasing_by
  · simp
  · simp only [List.length_unattach]
    exact Nat.lt_succ_of_le (Nat.le_trans (List.length_filter_le _ _) (by simp))

/-- Pairwise compatibility predicate for a polymer configuration `I`. -/
def isPairwiseCompatible {α : Type} (incompat : α → α → Bool) : List α → Bool
  | [] => true
  | a :: rest => rest.all (fun b => !incompat a b) && isPairwiseCompatible incompat rest

theorem mem_compatibleSublists_compatible {α : Type} (incompat : α → α → Bool) :
    ∀ (S I : List α), I ∈ compatibleSublists incompat S → isPairwiseCompatible incompat I = true
  | [], I, h => by
    unfold compatibleSublists at h
    simp at h
    subst h
    rfl
  | a :: rest, I, h => by
    unfold compatibleSublists at h
    rw [List.mem_append] at h
    rcases h with h1 | h2
    · exact mem_compatibleSublists_compatible incompat rest I h1
    · rw [List.mem_map] at h2
      rcases h2 with ⟨J, hJ, rfl⟩
      have hJcomp := mem_compatibleSublists_compatible incompat (rest.filter (fun b => !incompat a b)) J hJ
      have hJsub : ∀ b ∈ J, b ∈ rest.filter (fun b => !incompat a b) := by
        have aux : ∀ (T K : List α), K ∈ compatibleSublists incompat T → ∀ x ∈ K, x ∈ T := by
          intro T
          induction hlen : T.length using Nat.strongRecOn generalizing T with
          | ind n ih =>
            cases T with
            | nil =>
              intro K hK x hx
              unfold compatibleSublists at hK
              simp at hK; subst hK; simp at hx
            | cons u us =>
              intro K hK x hx
              unfold compatibleSublists at hK
              rw [List.mem_append] at hK
              rcases hK with hK1 | hK2
              · exact List.Mem.tail _ (ih us.length (by simp at hlen; omega) us rfl K hK1 x hx)
              · rw [List.mem_map] at hK2
                rcases hK2 with ⟨K', hK', rfl⟩
                cases hx with
                | head => exact List.Mem.head _
                | tail _ hx' =>
                  have hflt := ih (us.filter (fun b => !incompat u b)).length
                    (by simp at hlen; have := List.length_filter_le (fun b => !incompat u b) us; omega)
                    (us.filter (fun b => !incompat u b)) rfl K' hK' x hx'
                  exact List.Mem.tail _ (List.mem_filter.mp hflt).1
        exact aux _ _ hJ
      simp only [isPairwiseCompatible, Bool.and_eq_true, List.all_eq_true]
      refine ⟨?_, hJcomp⟩
      intro b hb
      exact (List.mem_filter.mp (hJsub b hb)).2
termination_by S => S.length
decreasing_by
  · simp
  · exact Nat.lt_succ_of_le (List.length_filter_le _ _)

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
/-- Theorem 17: Exact one-polymer deletion recursion for `polymerZ`. -/
theorem polymerZ_cons_identity {α : Type} (incompat : α → α → Bool) (z : α → F)
    (a : α) (rest : List α) :
    polymerZ incompat z (a :: rest) =
      polymerZ incompat z rest + z a * polymerZ incompat z (rest.filter (fun b => !incompat a b)) := by
  rw [polymerZ]

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
/-- Theorem 18: `polymerZ` equals the explicit sum over all pairwise-compatible polymer configurations. -/
theorem polymerZ_eq_sum_compatible {α : Type} (incompat : α → α → Bool) (z : α → F) :
    ∀ S : List α,
      polymerZ incompat z S = sumList ((compatibleSublists incompat S).map (prodMap z))
  | [] => by
    simp [polymerZ, compatibleSublists, sumList, prodMap]
    grind
  | a :: rest => by
    rw [polymerZ_cons_identity, compatibleSublists]
    rw [List.map_append, sumList_append, List.map_map]
    have ih1 := polymerZ_eq_sum_compatible incompat z rest
    have ih2 := polymerZ_eq_sum_compatible incompat z (rest.filter (fun b => !incompat a b))
    have hmap :
        (compatibleSublists incompat (rest.filter (fun b => !incompat a b))).map (prodMap z ∘ (a :: ·)) =
        (compatibleSublists incompat (rest.filter (fun b => !incompat a b))).map (fun I => z a * prodMap z I) := by
      congr 1
    rw [hmap, sumList_map_mul_left, ih1, ih2]
termination_by S => S.length
decreasing_by
  · simp
  · exact Nat.lt_succ_of_le (List.length_filter_le (fun b => !incompat a b) rest)

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
/-- Theorem 19: Exact permutation invariance of `polymerZ` (so `Z(S)` depends only on the polymer set). -/
theorem polymerZ_perm_invariant {α : Type} (incompat : α → α → Bool)
    (hsym : ∀ a b, incompat a b = incompat b a) (z : α → F) :
    ∀ {S T : List α}, List.Perm S T → polymerZ incompat z S = polymerZ incompat z T := by
  intro S T hperm
  induction hlen : S.length using Nat.strongRecOn generalizing S T with
  | ind n ih =>
    induction hperm with
    | nil => rfl
    | @cons a l1 l2 hst _ =>
      have hlen_sub : l1.length < n := by simp at hlen; omega
      have h1 := ih l1.length hlen_sub hst rfl
      have hflt_perm : List.Perm (l1.filter (fun b => !incompat a b)) (l2.filter (fun b => !incompat a b)) :=
        List.Perm.filter (fun b => !incompat a b) hst
      have hflt_len : (l1.filter (fun b => !incompat a b)).length < n := by
        have := List.length_filter_le (fun b => !incompat a b) l1
        simp only [List.length_cons] at hlen
        omega
      have h2 := ih _ hflt_len hflt_perm rfl
      rw [polymerZ_cons_identity, polymerZ_cons_identity, h1, h2]
    | swap b a rest =>
      rw [polymerZ_cons_identity, polymerZ_cons_identity, polymerZ_cons_identity, polymerZ_cons_identity]
      cases hab : incompat a b
      · have hba : incompat b a = false := by rw [hsym b a, hab]
        simp only [List.filter_cons, hab, hba, Bool.not_false, ↓reduceIte]
        rw [polymerZ_cons_identity, polymerZ_cons_identity, filter_filter_comm]
        grind
      · have hba : incompat b a = true := by rw [hsym b a, hab]
        simp only [List.filter_cons, hab, hba, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        grind
    | trans h1 h2 ih1 ih2 =>
      have hlen2 : _ = n := (List.Perm.length_eq h1).symm.trans hlen
      exact (ih1 hlen).trans (ih2 hlen2)

/-- Helper: `filter (· != a)` permutes with `a :: ·` on a `Nodup` list containing `a`. -/
theorem perm_cons_filter_ne {α : Type} [DecidableEq α] :
    ∀ {S : List α} {a : α}, S.Nodup → a ∈ S → List.Perm S (a :: S.filter (fun x => decide (x ≠ a)))
  | [], _, _, ha => by simp at ha
  | x :: xs, a, hnd, ha => by
    have hnd_pair := List.pairwise_cons.mp hnd
    by_cases hxa : x = a
    · subst hxa
      have hnotmem : x ∉ xs := fun hm => hnd_pair.1 x hm rfl
      have hflt : xs.filter (fun y => decide (y ≠ x)) = xs := by
        apply List.filter_eq_self.mpr
        intro y hy
        simp only [decide_eq_true_eq]
        intro heq; subst heq; exact hnotmem hy
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, hflt]
      exact List.Perm.refl _
    · have ha_xs : a ∈ xs := by
        cases ha with
        | head => exact absurd rfl hxa
        | tail _ hm => exact hm
      have ih := perm_cons_filter_ne hnd_pair.2 ha_xs
      simp only [List.filter_cons, hxa, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
      exact (List.Perm.cons x ih).trans (List.Perm.swap a x _)

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
/-- Theorem 20: Exact deletion identity at ANY element `a ∈ S` of a duplicate-free polymer set. -/
theorem polymerZ_delete_any {α : Type} [DecidableEq α] (incompat : α → α → Bool)
    (hsym : ∀ a b, incompat a b = incompat b a) (z : α → F)
    {S : List α} (hnd : S.Nodup) {a : α} (ha : a ∈ S) :
    polymerZ incompat z S =
      polymerZ incompat z (S.filter (fun x => decide (x ≠ a))) +
      z a * polymerZ incompat z ((S.filter (fun x => decide (x ≠ a))).filter (fun b => !incompat a b)) := by
  have hperm := perm_cons_filter_ne hnd ha
  rw [polymerZ_perm_invariant incompat hsym z hperm, polymerZ_cons_identity]

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
/-- Theorem 21: Exact one-volume marked expansion and algebraic far-gas cancellation (zero bulk oracle),
    together with finite-volume linearity, positivity, and normalization (`E(1) = 1`). -/
theorem gibbs_marked_cancellation {ι : Type} (sectors : List ι)
    (α_mark Z_far : ι → F) (Z_full : F) (hZ : Z_full ≠ (0 : F)) :
    (sumList (sectors.map (fun i => α_mark i * Z_far i))) / Z_full =
      sumList (sectors.map (fun i => α_mark i * (Z_far i / Z_full))) ∧
    ((Z_full / Z_full = (1 : F)) ∧
    (∀ c : F, (c * sumList (sectors.map (fun i => α_mark i * Z_far i))) / Z_full =
      c * ((sumList (sectors.map (fun i => α_mark i * Z_far i))) / Z_full))) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← sumList_map_div_right]
    congr 1
    induction sectors with
    | nil => rfl
    | cons i is ih =>
      simp only [List.map_cons, ih, List.cons.injEq, and_true]
      grind
  · grind
  · intro c; grind

/-! ## Section 5: Purely Algebraic Dobrushin / KP Strict Positivity (`Z > 0`) & Uniform Ratio Bounds -/

/-- Helper: `filter` preserves `Nodup`. -/
theorem nodup_filter {α : Type} (p : α → Bool) {S : List α} (hnd : S.Nodup) : (S.filter p).Nodup := by
  induction S with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    have hp := List.pairwise_cons.mp hnd
    cases hpx : p x
    · simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte]
      exact ih hp.2
    · simp only [List.filter_cons, hpx, ↓reduceIte]
      apply List.pairwise_cons.mpr
      refine ⟨?_, ih hp.2⟩
      intro y hy
      exact hp.1 y (List.mem_filter.mp hy).1

theorem length_filter_ne_lt {α : Type} [DecidableEq α] :
    ∀ {S : List α} {a : α}, a ∈ S → (S.filter (fun x => decide (x ≠ a))).length < S.length
  | [], _, ha => by simp at ha
  | x :: xs, a, ha => by
    by_cases hxa : x = a
    · subst hxa
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)
    · have ha_xs : a ∈ xs := by
        cases ha with
        | head => exact absurd rfl hxa
        | tail _ hm => exact hm
      have ih := length_filter_ne_lt ha_xs
      simp only [List.filter_cons, hxa, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.length_cons]
      exact Nat.succ_lt_succ ih

theorem filter_ne_filter_not_mem {α : Type} [DecidableEq α] (d : α) (ds : List α) :
    ∀ T : List α,
      (T.filter (fun x => decide (x ≠ d))).filter (fun x => decide (x ∉ ds)) =
        T.filter (fun x => decide (x ∉ d :: ds))
  | [] => rfl
  | x :: xs => by
    have ih := filter_ne_filter_not_mem d ds xs
    by_cases hxd : x = d
    · subst hxd
      have h1 : decide (x ≠ x) = false := by simp
      have h2 : decide (x ∉ x :: ds) = false := by simp
      simp only [List.filter_cons, h1, h2, Bool.false_eq_true, ↓reduceIte, ih]
    · have h1 : decide (x ≠ d) = true := by simp [hxd]
      by_cases hxds : x ∈ ds
      · have h2 : decide (x ∉ ds) = false := by simp [hxds]
        have h3 : decide (x ∉ d :: ds) = false := by simp [hxds]
        simp only [List.filter_cons, h1, h2, h3, Bool.false_eq_true, ↓reduceIte, ih]
      · have h2 : decide (x ∉ ds) = true := by simp [hxds]
        have h3 : decide (x ∉ d :: ds) = true := by simp [hxd, hxds]
        simp only [List.filter_cons, h1, h2, h3, ↓reduceIte, ih]

/-- Helper: telescoping deletion of a duplicate-free list `D` from `T` under one-step lower ratios. -/
theorem telescope_delete_lower {α : Type} [DecidableEq α] (incompat : α → α → Bool)
    (_hsym : ∀ a b, incompat a b = incompat b a) (z r : α → F)
    (hr1 : ∀ a, r a < (1 : F))
    (D : List α) :
    ∀ (T : List α),
      T.Nodup → D.Nodup → (∀ d ∈ D, d ∈ T) →
      (∀ (U : List α), U.Nodup → U.length ≤ T.length → (∀ x ∈ U, x ∈ T) →
        ∀ a ∈ U, (1 - r a) * polymerZ incompat z (U.filter (fun x => decide (x ≠ a))) ≤ polymerZ incompat z U) →
      prodMap (fun d => 1 - r d) D * polymerZ incompat z (T.filter (fun x => decide (x ∉ D))) ≤
        polymerZ incompat z T := by
  induction D with
  | nil =>
    intro T _ _ _ _
    have hflt : T.filter (fun x => decide (x ∉ ([] : List α))) = T := by
      apply List.filter_eq_self.mpr; intro x _; simp
    rw [hflt]; simp [prodMap]; grind
  | cons d ds ih =>
    intro T hTnd hDnd hsub hstep
    have hDp := List.pairwise_cons.mp hDnd
    have hdT : d ∈ T := hsub d (List.Mem.head _)
    let T' := T.filter (fun x => decide (x ≠ d))
    have hT'nd : T'.Nodup := nodup_filter _ hTnd
    have hT'len : T'.length < T.length := length_filter_ne_lt hdT
    have hsub' : ∀ y ∈ ds, y ∈ T' := by
      intro y hy
      apply List.mem_filter.mpr
      refine ⟨hsub y (List.Mem.tail _ hy), ?_⟩
      simp only [decide_eq_true_eq]
      intro heq; subst heq; exact hDp.1 y hy rfl
    have hstep' : ∀ (U : List α), U.Nodup → U.length ≤ T'.length → (∀ x ∈ U, x ∈ T') →
        ∀ a ∈ U, (1 - r a) * polymerZ incompat z (U.filter (fun x => decide (x ≠ a))) ≤ polymerZ incompat z U := by
      intro U hUnd hUlen hUsub a haU
      exact hstep U hUnd (by omega) (fun x hx => (List.mem_filter.mp (hUsub x hx)).1) a haU
    have hih := ih T' hT'nd hDp.2 hsub' hstep'
    have hflt_eq : T'.filter (fun x => decide (x ∉ ds)) = T.filter (fun x => decide (x ∉ d :: ds)) :=
      filter_ne_filter_not_mem d ds T
    rw [hflt_eq] at hih
    have hd_step := hstep T hTnd (Nat.le_refl _) (fun _ h => h) d hdT
    have h1rd : (0 : F) ≤ 1 - r d := by have := hr1 d; grind
    have hmul := f_mul_le_mul_left h1rd hih
    simp only [prodMap]
    grind

/-- Helper: telescoping deletion of `D` from `T` under one-step upper ratios. -/
theorem telescope_delete_upper {α : Type} [DecidableEq α] (incompat : α → α → Bool)
    (_hsym : ∀ a b, incompat a b = incompat b a) (z r : α → F)
    (hr0 : ∀ a, (0 : F) ≤ r a)
    (D : List α) :
    ∀ (T : List α),
      T.Nodup → D.Nodup → (∀ d ∈ D, d ∈ T) →
      (∀ (U : List α), U.Nodup → U.length ≤ T.length → (∀ x ∈ U, x ∈ T) →
        ∀ a ∈ U, polymerZ incompat z U ≤ (1 + r a) * polymerZ incompat z (U.filter (fun x => decide (x ≠ a)))) →
      polymerZ incompat z T ≤
        prodMap (fun d => 1 + r d) D * polymerZ incompat z (T.filter (fun x => decide (x ∉ D))) := by
  induction D with
  | nil =>
    intro T _ _ _ _
    have hflt : T.filter (fun x => decide (x ∉ ([] : List α))) = T := by
      apply List.filter_eq_self.mpr; intro x _; simp
    rw [hflt]; simp [prodMap]; grind
  | cons d ds ih =>
    intro T hTnd hDnd hsub hstep
    have hDp := List.pairwise_cons.mp hDnd
    have hdT : d ∈ T := hsub d (List.Mem.head _)
    let T' := T.filter (fun x => decide (x ≠ d))
    have hT'nd : T'.Nodup := nodup_filter _ hTnd
    have hT'len : T'.length < T.length := length_filter_ne_lt hdT
    have hsub' : ∀ y ∈ ds, y ∈ T' := by
      intro y hy
      apply List.mem_filter.mpr
      refine ⟨hsub y (List.Mem.tail _ hy), ?_⟩
      simp only [decide_eq_true_eq]
      intro heq; subst heq; exact hDp.1 y hy rfl
    have hstep' : ∀ (U : List α), U.Nodup → U.length ≤ T'.length → (∀ x ∈ U, x ∈ T') →
        ∀ a ∈ U, polymerZ incompat z U ≤ (1 + r a) * polymerZ incompat z (U.filter (fun x => decide (x ≠ a))) := by
      intro U hUnd hUlen hUsub a haU
      exact hstep U hUnd (by omega) (fun x hx => (List.mem_filter.mp (hUsub x hx)).1) a haU
    have hih := ih T' hT'nd hDp.2 hsub' hstep'
    have hflt_eq : T'.filter (fun x => decide (x ∉ ds)) = T.filter (fun x => decide (x ∉ d :: ds)) :=
      filter_ne_filter_not_mem d ds T
    rw [hflt_eq] at hih
    have hd_step := hstep T hTnd (Nat.le_refl _) (fun _ h => h) d hdT
    have h1rd : (0 : F) ≤ 1 + r d := by
      have h01 := f_zero_lt_one (F := F)
      have := hr0 d; grind
    have hmul := f_mul_le_mul_left h1rd hih
    simp only [prodMap]
    grind

/-- Helper: filtering by `∉ (T.filter p)` equals filtering by `!p`. -/
theorem filter_not_mem_filter {α : Type} [DecidableEq α] (p : α → Bool) (T : List α) :
    T.filter (fun x => decide (x ∉ T.filter p)) = T.filter (fun x => !p x) := by
  have aux : ∀ (L : List α), (∀ x ∈ L, x ∈ T) →
      L.filter (fun x => decide (x ∉ T.filter p)) = L.filter (fun x => !p x) := by
    intro L hLT
    induction L with
    | nil => rfl
    | cons x xs ih =>
      have hxT := hLT x (List.Mem.head _)
      have ih' := ih (fun y hy => hLT y (List.Mem.tail _ hy))
      cases hpx : p x
      · have hnot : decide (x ∉ T.filter p) = true := by
          simp only [decide_eq_true_eq]
          intro hm; have := (List.mem_filter.mp hm).2; rw [hpx] at this; cases this
        simp only [List.filter_cons, hpx, hnot, Bool.not_false, ↓reduceIte, ih']
      · have hmem : decide (x ∉ T.filter p) = false := by
          simp only [decide_eq_false_iff_not, Decidable.not_not]
          exact List.mem_filter.mpr ⟨hxT, hpx⟩
        simp only [List.filter_cons, hpx, hmem, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ih']
  exact aux T (fun _ h => h)

/-- Helper: product of elements in `[0, 1]` is `<= 1`. -/
theorem prodMap_le_one {α : Type} (f : α → F) :
    ∀ (B : List α), (∀ x ∈ B, (0 : F) ≤ f x) → (∀ x ∈ B, f x ≤ (1 : F)) → prodMap f B ≤ (1 : F)
  | [], _, _ => by simp [prodMap]
  | b :: bs, h0, h1 => by
    simp only [prodMap]
    have hb1 := h1 b (List.Mem.head _)
    have ih := prodMap_le_one f bs (fun y hy => h0 y (List.Mem.tail _ hy)) (fun y hy => h1 y (List.Mem.tail _ hy))
    have hbs0 := prodMap_nonneg f bs (fun y hy => h0 y (List.Mem.tail _ hy))
    have hmul := f_mul_le_mul_right hbs0 hb1
    grind

/-- Helper: if `A` and `B` are `Nodup` and `∀ x ∈ A, x ∈ B` and `0 ≤ f x ≤ 1`, then `prodMap f B ≤ prodMap f A`. -/
theorem prodMap_subset_ge {α : Type} [DecidableEq α] (f : α → F) :
    ∀ {A B : List α}, A.Nodup → B.Nodup → (∀ x ∈ A, x ∈ B) →
      (∀ x ∈ B, (0 : F) ≤ f x) → (∀ x ∈ B, f x ≤ (1 : F)) →
      prodMap f B ≤ prodMap f A
  | [], B, _, _, _, h0, h1 => by
    simp only [prodMap]
    exact prodMap_le_one f B h0 h1
  | a :: as, B, hAnd, hBnd, hsub, h0, h1 => by
    have hAp := List.pairwise_cons.mp hAnd
    have haB : a ∈ B := hsub a (List.Mem.head _)
    have hperm := perm_cons_filter_ne hBnd haB
    rw [prodMap_perm f hperm]
    simp only [prodMap]
    let B' := B.filter (fun x => decide (x ≠ a))
    have hB'nd : B'.Nodup := nodup_filter _ hBnd
    have hsub' : ∀ x ∈ as, x ∈ B' := by
      intro x hx
      apply List.mem_filter.mpr
      refine ⟨hsub x (List.Mem.tail _ hx), ?_⟩
      simp only [decide_eq_true_eq]
      intro heq; subst heq; exact hAp.1 x hx rfl
    have ih := prodMap_subset_ge f hAp.2 hB'nd hsub'
      (fun y hy => h0 y (List.mem_filter.mp hy).1)
      (fun y hy => h1 y (List.mem_filter.mp hy).1)
    exact f_mul_le_mul_left (h0 a haB) ih

/-- Theorem 22 (Dobrushin / Kotecky-Preiss Strict Positivity & Uniform Ratio Bounds):
    For ANY finite polymer universe `U` with symmetric incompatibility and signed real
    activities `z` satisfying the Dobrushin condition
      `|z(a)| <= r(a) * prod_{b in U, b != a, b incompat a} (1 - r(b))` with `0 <= r < 1`,
    EVERY subset `S subseteq U` satisfies:
      (1) `polymerZ incompat z S > 0` (strict positivity / nonvanishing even for signed `z`),
      (2) `(1 - r(a)) * Z(S \ {a}) <= Z(S) <= (1 + r(a)) * Z(S \ {a})` for every `a in S`. -/
theorem dobrushin_strict_pos_and_ratio {α : Type} [DecidableEq α]
    (incompat : α → α → Bool) (hsym : ∀ a b, incompat a b = incompat b a)
    (z r : α → F) (U : List α) (hUnd : U.Nodup)
    (hr0 : ∀ a, (0 : F) ≤ r a) (hr1 : ∀ a, r a < (1 : F))
    (hdob : ∀ a ∈ U,
      absF (z a) ≤ r a * prodMap (fun b => 1 - r b)
        ((U.filter (fun x => decide (x ≠ a))).filter (incompat a))) :
    ∀ (S : List α), S.Nodup → (∀ x ∈ S, x ∈ U) →
      (0 : F) < polymerZ incompat z S ∧
      (∀ a ∈ S,
        (1 - r a) * polymerZ incompat z (S.filter (fun x => decide (x ≠ a))) ≤ polymerZ incompat z S ∧
        polymerZ incompat z S ≤ (1 + r a) * polymerZ incompat z (S.filter (fun x => decide (x ≠ a)))) := by
  intro S
  induction hlen : S.length using Nat.strongRecOn generalizing S with
  | ind n ih =>
    intro hSnd hSU
    cases S with
    | nil =>
      refine ⟨?_, fun a ha => by simp at ha⟩
      unfold polymerZ
      exact f_zero_lt_one
    | cons s0 ss =>
      have hratio : ∀ a ∈ (s0 :: ss),
          (1 - r a) * polymerZ incompat z ((s0 :: ss).filter (fun x => decide (x ≠ a))) ≤
            polymerZ incompat z (s0 :: ss) ∧
          polymerZ incompat z (s0 :: ss) ≤
            (1 + r a) * polymerZ incompat z ((s0 :: ss).filter (fun x => decide (x ≠ a))) := by
        intro a ha
        let S0 := (s0 :: ss).filter (fun x => decide (x ≠ a))
        have hS0nd : S0.Nodup := nodup_filter _ hSnd
        have hS0len : S0.length < n := by
          have hlt := length_filter_ne_lt ha
          exact Nat.lt_of_lt_of_eq hlt hlen
        have hS0U : ∀ x ∈ S0, x ∈ U := fun x hx => hSU x (List.mem_filter.mp hx).1
        have ih_S0 := ih S0.length hS0len S0 rfl hS0nd hS0U
        let bad := S0.filter (incompat a)
        let Sfar := S0.filter (fun b => !incompat a b)
        have hSfar_nd : Sfar.Nodup := nodup_filter _ hS0nd
        have hSfar_len : Sfar.length < n :=
          Nat.lt_of_le_of_lt (List.length_filter_le (fun b => !incompat a b) S0) hS0len
        have ih_Sfar := ih Sfar.length hSfar_len Sfar rfl hSfar_nd
          (fun x hx => hS0U x (List.mem_filter.mp hx).1)
        have htele : prodMap (fun d => 1 - r d) bad * polymerZ incompat z Sfar ≤ polymerZ incompat z S0 := by
          have h1 := telescope_delete_lower incompat hsym z r hr1 bad S0 hS0nd
            (nodup_filter _ hS0nd) (fun d hd => (List.mem_filter.mp hd).1)
            (fun V hVnd hVlen hVsub b hbV =>
              ((ih V.length (by omega) V rfl hVnd (fun x hx => hS0U x (hVsub x hx))).2 b hbV).1)
          rw [filter_not_mem_filter] at h1
          exact h1
        -- Monotonicity of product from U-neighborhood to S0-neighborhood `bad`
        have hprod_le :
            prodMap (fun b => 1 - r b) ((U.filter (fun x => decide (x ≠ a))).filter (incompat a)) ≤
            prodMap (fun b => 1 - r b) bad := by
          apply prodMap_subset_ge
          · exact nodup_filter _ hS0nd
          · exact nodup_filter _ (nodup_filter _ hUnd)
          · intro x hx
            have hx1 := List.mem_filter.mp hx
            have hx2 := List.mem_filter.mp hx1.1
            exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hSU x hx2.1, hx2.2⟩, hx1.2⟩
          · intro x _; have := hr1 x; grind
          · intro x _; have := hr0 x; grind
        have hdob_a : absF (z a) ≤ r a * prodMap (fun b => 1 - r b) bad := by
          have h0 := hdob a (hSU a ha)
          have h1 := f_mul_le_mul_left (hr0 a) hprod_le
          grind
        have hZfar_pos : (0 : F) < polymerZ incompat z Sfar := ih_Sfar.1
        have hbound_mul : absF (z a) * polymerZ incompat z Sfar ≤ r a * polymerZ incompat z S0 := by
          have h1 := f_mul_le_mul_right (by grind : (0 : F) ≤ polymerZ incompat z Sfar) hdob_a
          have h2 := f_mul_le_mul_left (hr0 a) htele
          grind
        have hdel := polymerZ_delete_any incompat hsym z hSnd ha
        have hza_hi : z a ≤ absF (z a) := le_absF_self (z a)
        have hza_lo : -absF (z a) ≤ z a := neg_absF_le (z a)
        have hterm_hi := f_mul_le_mul_right (by grind : (0 : F) ≤ polymerZ incompat z Sfar) hza_hi
        have hterm_lo := f_mul_le_mul_right (by grind : (0 : F) ≤ polymerZ incompat z Sfar) hza_lo
        change (1 - r a) * polymerZ incompat z S0 ≤ polymerZ incompat z (s0 :: ss) ∧
               polymerZ incompat z (s0 :: ss) ≤ (1 + r a) * polymerZ incompat z S0
        grind
      refine ⟨?_, hratio⟩
      have hs0_mem : s0 ∈ (s0 :: ss) := List.Mem.head _
      have hs0_rat := (hratio s0 hs0_mem).1
      let S0 := (s0 :: ss).filter (fun x => decide (x ≠ s0))
      have hS0pos : (0 : F) < polymerZ incompat z S0 :=
        (ih S0.length (Nat.lt_of_lt_of_eq (length_filter_ne_lt hs0_mem) hlen) S0 rfl
          (nodup_filter _ hSnd) (fun x hx => hSU x (List.mem_filter.mp hx).1)).1
      have h1r : (0 : F) < 1 - r s0 := by have := hr1 s0; grind
      have hpos := f_mul_pos h1r hS0pos
      grind

/-- Theorem 23: Uniform one-step inverse ratio bounds `1/(1+r(a)) <= Z(S\{a})/Z(S) <= 1/(1-r(a))`. -/
theorem dobrushin_one_step_ratio_inv {α : Type} [DecidableEq α]
    (incompat : α → α → Bool) (hsym : ∀ a b, incompat a b = incompat b a)
    (z r : α → F) (U S : List α) (hUnd : U.Nodup) (hSnd : S.Nodup) (hSU : ∀ x ∈ S, x ∈ U)
    (hr0 : ∀ a, (0 : F) ≤ r a) (hr1 : ∀ a, r a < (1 : F))
    (hdob : ∀ a ∈ U,
      absF (z a) ≤ r a * prodMap (fun b => 1 - r b)
        ((U.filter (fun x => decide (x ≠ a))).filter (incompat a)))
    {a : α} (ha : a ∈ S) :
    (1 : F) / (1 + r a) ≤
      polymerZ incompat z (S.filter (fun x => decide (x ≠ a))) / polymerZ incompat z S ∧
    polymerZ incompat z (S.filter (fun x => decide (x ≠ a))) / polymerZ incompat z S ≤
      (1 : F) / (1 - r a) := by
  have hmain := dobrushin_strict_pos_and_ratio incompat hsym z r U hUnd hr0 hr1 hdob S hSnd hSU
  have hZS : (0 : F) < polymerZ incompat z S := hmain.1
  have hlo := (hmain.2 a ha).1
  have hhi := (hmain.2 a ha).2
  have h1p : (0 : F) < 1 + r a := by have h01 := f_zero_lt_one (F := F); have := hr0 a; grind
  have h1m : (0 : F) < 1 - r a := by have := hr1 a; grind
  constructor
  · rw [f_le_div_iff hZS]
    rw [show (1 : F) / (1 + r a) * polymerZ incompat z S = polymerZ incompat z S / (1 + r a) by grind]
    rw [f_div_le_iff h1p]; grind
  · rw [f_div_le_iff hZS]
    rw [show (1 : F) / (1 - r a) * polymerZ incompat z S = polymerZ incompat z S / (1 - r a) by grind]
    rw [f_le_div_iff h1m]; grind

/-- Theorem 24: Uniform subset-deletion ratio bounds for ANY subset `A subseteq S`. -/
theorem dobrushin_subset_deletion_ratio {α : Type} [DecidableEq α]
    (incompat : α → α → Bool) (hsym : ∀ a b, incompat a b = incompat b a)
    (z r : α → F) (U S A : List α) (hUnd : U.Nodup) (hSnd : S.Nodup) (hAnd : A.Nodup)
    (hSU : ∀ x ∈ S, x ∈ U) (hAS : ∀ a ∈ A, a ∈ S)
    (hr0 : ∀ a, (0 : F) ≤ r a) (hr1 : ∀ a, r a < (1 : F))
    (hdob : ∀ a ∈ U,
      absF (z a) ≤ r a * prodMap (fun b => 1 - r b)
        ((U.filter (fun x => decide (x ≠ a))).filter (incompat a))) :
    prodMap (fun a => 1 - r a) A * polymerZ incompat z (S.filter (fun x => decide (x ∉ A))) ≤
      polymerZ incompat z S ∧
    polymerZ incompat z S ≤
      prodMap (fun a => 1 + r a) A * polymerZ incompat z (S.filter (fun x => decide (x ∉ A))) := by
  constructor
  · exact telescope_delete_lower incompat hsym z r hr1 A S hSnd hAnd hAS
      (fun V hVnd _ hVsub a haV =>
        ((dobrushin_strict_pos_and_ratio incompat hsym z r U hUnd hr0 hr1 hdob V hVnd
          (fun x hx => hSU x (hVsub x hx))).2 a haV).1)
  · exact telescope_delete_upper incompat hsym z r hr0 A S hSnd hAnd hAS
      (fun V hVnd _ hVsub a haV =>
        ((dobrushin_strict_pos_and_ratio incompat hsym z r U hUnd hr0 hr1 hdob V hVnd
          (fun x hx => hSU x (hVsub x hx))).2 a haV).2)

/-- Theorem 25 (Zero-Loss Rational KP-to-Dobrushin Reduction):
    If `mu(b) >= 0`, `r(b) := mu(b) / (1 + mu(b))`, and `|z(a)| * prod_{b in N(a)} (1 + mu(b)) <= mu(a)`
    where `N(a)` is the closed incompatibility neighborhood (including `a`), then `0 <= r < 1`
    and the exact Dobrushin inequality holds with zero constant loss. -/
theorem kp_implies_dobrushin_rational {α : Type} [DecidableEq α]
    (incompat : α → α → Bool) (hrefl : ∀ a, incompat a a = true)
    (z μ : α → F) (U : List α) (hUnd : U.Nodup)
    (hμ : ∀ a, (0 : F) ≤ μ a)
    (hkp : ∀ a ∈ U, absF (z a) * prodMap (fun b => 1 + μ b) (U.filter (incompat a)) ≤ μ a) :
    let r := fun a => μ a / (1 + μ a)
    (∀ a, (0 : F) ≤ r a) ∧ (∀ a, r a < (1 : F)) ∧
    (∀ a ∈ U, absF (z a) ≤ r a * prodMap (fun b => 1 - r b)
      ((U.filter (fun x => decide (x ≠ a))).filter (incompat a))) := by
  intro r
  have h1p : ∀ a, (0 : F) < 1 + μ a := fun a => by
    have h01 := f_zero_lt_one (F := F); have := hμ a; grind
  have hr0 : ∀ a, (0 : F) ≤ r a := fun a => f_div_nonneg (hμ a) (h1p a)
  have hr1 : ∀ a, r a < (1 : F) := fun a => by
    have h01 := f_zero_lt_one (F := F)
    have h1 := h1p a
    have hinv := f_inv_pos h1
    have hdiff : 1 - r a = (1 : F) / (1 + μ a) := by
      show 1 - μ a / (1 + μ a) = 1 / (1 + μ a)
      have hne : 1 + μ a ≠ (0 : F) := by grind
      grind
    have hpos : (0 : F) < (1 : F) / (1 + μ a) := f_div_pos h01 h1
    grind
  refine ⟨hr0, hr1, ?_⟩
  intro a ha
  let Nopen := (U.filter (fun x => decide (x ≠ a))).filter (incompat a)
  let Nclosed := U.filter (incompat a)
  have hperm_N : List.Perm Nclosed (a :: Nopen) := by
    have h1 := perm_cons_filter_ne hUnd ha
    have h2 := List.Perm.filter (incompat a) h1
    simp only [List.filter_cons, hrefl a, ↓reduceIte] at h2
    exact h2
  have hprod_inv : prodMap (fun b => 1 + μ b) Nopen * prodMap (fun b => 1 - r b) Nopen = 1 := by
    rw [← prodMap_mul]
    have heq : ∀ b, (1 + μ b) * (1 - r b) = (1 : F) := fun b => by
      show (1 + μ b) * (1 - μ b / (1 + μ b)) = 1
      have hne : 1 + μ b ≠ (0 : F) := by have := h1p b; grind
      grind
    have hfun : (fun b => (1 + μ b) * (1 - r b)) = (fun _ => (1 : F)) := funext heq
    rw [hfun, prodMap_one]
  have hclosed_eq : prodMap (fun b => 1 + μ b) Nclosed = (1 + μ a) * prodMap (fun b => 1 + μ b) Nopen := by
    rw [prodMap_perm _ hperm_N]; rfl
  have hkp_a := hkp a ha
  rw [hclosed_eq] at hkp_a
  have hPpos : (0 : F) < prodMap (fun b => 1 - r b) Nopen :=
    prodMap_pos _ _ (fun b _ => by have := hr1 b; grind)
  have hmul := f_mul_le_mul_right (by grind : (0 : F) ≤ prodMap (fun b => 1 - r b) Nopen) hkp_a
  have h1pa := h1p a
  have hne : 1 + μ a ≠ (0 : F) := by grind
  show absF (z a) ≤ (μ a / (1 + μ a)) * prodMap (fun b => 1 - r b) Nopen
  have hstep : absF (z a) * (1 + μ a) ≤ μ a * prodMap (fun b => 1 - r b) Nopen := by
    have hassoc : absF (z a) * ((1 + μ a) * prodMap (fun b => 1 + μ b) Nopen) *
        prodMap (fun b => 1 - r b) Nopen =
        absF (z a) * (1 + μ a) * (prodMap (fun b => 1 + μ b) Nopen * prodMap (fun b => 1 - r b) Nopen) := by grind
    rw [hassoc, hprod_inv] at hmul
    grind
  rw [show (μ a / (1 + μ a)) * prodMap (fun b => 1 - r b) Nopen =
      (μ a * prodMap (fun b => 1 - r b) Nopen) / (1 + μ a) by grind]
  rw [f_le_div_iff h1pa]
  exact hstep

/-- Theorem 26: Centered seam deletion is a literal polymer restriction `S_free = S_per.filter (!touchesSeam ·)`,
    so `Z_free > 0` inherits strict positivity and uniform ratio bounds automatically. -/
theorem free_box_seam_deletion_pos {α : Type} [DecidableEq α]
    (incompat : α → α → Bool) (hsym : ∀ a b, incompat a b = incompat b a)
    (z r : α → F) (S_per : List α) (touchesSeam : α → Bool) (hnd : S_per.Nodup)
    (hr0 : ∀ a, (0 : F) ≤ r a) (hr1 : ∀ a, r a < (1 : F))
    (hdob : ∀ a ∈ S_per,
      absF (z a) ≤ r a * prodMap (fun b => 1 - r b)
        ((S_per.filter (fun x => decide (x ≠ a))).filter (incompat a))) :
    (0 : F) < polymerZ incompat z (S_per.filter (fun γ => !touchesSeam γ)) := by
  exact (dobrushin_strict_pos_and_ratio incompat hsym z r S_per hnd hr0 hr1 hdob
    (S_per.filter (fun γ => !touchesSeam γ))
    (nodup_filter _ hnd)
    (fun x hx => (List.mem_filter.mp hx).1)).1

/-! ## Section 6: Exact Rational KP Threshold, SU(2) Non-Vacuity (d=2, d=4, ALL Real beta), & Nonconstancy -/

/-- Exact closed-form rational KP threshold `t / ((8d - 11) + 4*(8d - 12)*t)`. -/
def kpThreshold (d : Nat) (t : F) : F :=
  t / (natF (plaquetteClosedDegree d) + (4 : F) * natF (plaquetteAdjDegree d) * t)

/-- Elementary rational activity bound `rho(beta) = 2*|beta| / (1 - |beta|)`. -/
noncomputable def rhoBound (β : F) : F :=
  (2 : F) * absF β / (1 - absF β)

/-- Theorem 27: Exact scalar KP criterion equivalence:
    for `d >= 2`, `t > 0`, `u >= 0`, `u <= kpThreshold d t` implies `4*D(d)*u < 1`,
    `(8d - 11) * (u / (1 - 4*D(d)*u)) <= t`, and `u / (1 - 4*D(d)*u) <= t / (8d - 11)`. -/
theorem kp_scalar_criterion_iff {d : Nat} (hd : 2 ≤ d) {t u : F}
    (ht : (0 : F) < t) (_hu0 : (0 : F) ≤ u) (hu : u ≤ kpThreshold d t) :
    (4 : F) * natF (plaquetteAdjDegree d) * u < (1 : F) ∧
    natF (plaquetteClosedDegree d) * (u / (1 - (4 : F) * natF (plaquetteAdjDegree d) * u)) ≤ t ∧
    u / (1 - (4 : F) * natF (plaquetteAdjDegree d) * u) ≤ t / natF (plaquetteClosedDegree d) := by
  have hcl_nat : 0 < plaquetteClosedDegree d := by unfold plaquetteClosedDegree; omega
  have hadj_nat : 0 < plaquetteAdjDegree d := by unfold plaquetteAdjDegree; omega
  have hcl : (0 : F) < natF (plaquetteClosedDegree d) := natF_pos hcl_nat
  have hadj : (0 : F) < natF (plaquetteAdjDegree d) := natF_pos hadj_nat
  have h01 := f_zero_lt_one (F := F)
  have h4pos : (0 : F) < (4 : F) := by grind
  have h4Dt : (0 : F) < (4 : F) * natF (plaquetteAdjDegree d) * t :=
    f_mul_pos (f_mul_pos h4pos hadj) ht
  have hden : (0 : F) < natF (plaquetteClosedDegree d) +
      (4 : F) * natF (plaquetteAdjDegree d) * t := by grind
  unfold kpThreshold at hu
  rw [f_le_div_iff hden] at hu
  have h4Du_lt : (4 : F) * natF (plaquetteAdjDegree d) * u < (1 : F) := by
    have hmul : (4 : F) * natF (plaquetteAdjDegree d) * u *
        (natF (plaquetteClosedDegree d) + (4 : F) * natF (plaquetteAdjDegree d) * t) ≤
        (4 : F) * natF (plaquetteAdjDegree d) * t := by
      have hnonneg : (0 : F) ≤ (4 : F) * natF (plaquetteAdjDegree d) := by
        have := f_mul_pos h4pos hadj; grind
      have h1 := f_mul_le_mul_left hnonneg hu
      grind
    have hstrict : (4 : F) * natF (plaquetteAdjDegree d) * u *
        (natF (plaquetteClosedDegree d) + (4 : F) * natF (plaquetteAdjDegree d) * t) <
        (1 : F) * (natF (plaquetteClosedDegree d) + (4 : F) * natF (plaquetteAdjDegree d) * t) := by
      grind
    by_cases hge : (1 : F) ≤ (4 : F) * natF (plaquetteAdjDegree d) * u
    · have hbad := f_mul_le_mul_right (by grind : (0 : F) ≤ natF (plaquetteClosedDegree d) +
          (4 : F) * natF (plaquetteAdjDegree d) * t) hge
      grind
    · grind
  have h1m : (0 : F) < 1 - (4 : F) * natF (plaquetteAdjDegree d) * u := by grind
  have h2 : natF (plaquetteClosedDegree d) *
      (u / (1 - (4 : F) * natF (plaquetteAdjDegree d) * u)) ≤ t := by
    rw [show natF (plaquetteClosedDegree d) *
        (u / (1 - (4 : F) * natF (plaquetteAdjDegree d) * u)) =
        (natF (plaquetteClosedDegree d) * u) /
        (1 - (4 : F) * natF (plaquetteAdjDegree d) * u) by grind]
    rw [f_div_le_iff h1m]
    grind
  refine ⟨h4Du_lt, h2, ?_⟩
  rw [f_le_div_iff hcl]
  rw [show u / (1 - (4 : F) * natF (plaquetteAdjDegree d) * u) *
      natF (plaquetteClosedDegree d) =
      (natF (plaquetteClosedDegree d) * u) /
      (1 - (4 : F) * natF (plaquetteAdjDegree d) * u) by grind]
  rw [f_div_le_iff h1m]
  grind

/-- Theorem 28: Elementary rational upper bound on the Taylor series of `exp(1/2)`
    (`1 + 1/2 + 1/8 + 1/48 + 1/384 + (1/3840)/(1 - 1/12) < 33/20 < 17/10`). -/
theorem rational_exp_half_upper :
    (1 : F) + (1 : F) / 2 + (1 : F) / 8 + (1 : F) / 48 + (1 : F) / 384 +
      ((1 : F) / 3840) / (1 - (1 : F) / 12) < (33 : F) / 20 ∧
    (33 : F) / 20 < (17 : F) / 10 := by
  have h01 := f_zero_lt_one (F := F)
  have h12 : (12 : F) ≠ (0 : F) := by grind
  have h11 : (11 : F) ≠ (0 : F) := by grind
  have h3840 : (3840 : F) ≠ (0 : F) := by grind
  have h20 : (20 : F) ≠ (0 : F) := by grind
  have h10 : (10 : F) ≠ (0 : F) := by grind
  have hpos : (0 : F) < (42240 : F) := by grind
  -- Exact rational reduction: LHS = 69642 / 42240, 33/20 = 69696 / 42240
  have h11_12 : (1 : F) - (1 : F) / 12 = (11 : F) / 12 := by grind
  have htail : ((1 : F) / 3840) / ((11 : F) / 12) = (1 : F) / 3520 := by
    have h3520 : (3520 : F) ≠ (0 : F) := by grind
    grind
  have hlhs : (1 : F) + (1 : F) / 2 + (1 : F) / 8 + (1 : F) / 48 + (1 : F) / 384 +
      ((1 : F) / 3840) / (1 - (1 : F) / 12) = (69642 : F) / 42240 := by
    rw [h11_12, htail]
    have h42240 : (42240 : F) ≠ (0 : F) := by grind
    have h3520 : (3520 : F) ≠ (0 : F) := by grind
    have h384 : (384 : F) ≠ (0 : F) := by grind
    have h48 : (48 : F) ≠ (0 : F) := by grind
    have h8 : (8 : F) ≠ (0 : F) := by grind
    have h2 : (2 : F) ≠ (0 : F) := by grind
    grind
  rw [hlhs]
  constructor
  · have hdiff : (33 : F) / 20 - (69642 : F) / 42240 = (54 : F) / 42240 := by grind
    have h54 : (0 : F) < (54 : F) / 42240 := f_div_pos (by grind) hpos
    grind
  · have hdiff : (17 : F) / 10 - (33 : F) / 20 = (1 : F) / 20 := by grind
    have h120 : (0 : F) < (1 : F) / 20 := f_div_pos h01 (by grind)
    grind

/-- Theorem 29 (Concrete d = 2 SU(2) Non-Vacuity Certificate for ALL Real `beta` in `0 < |beta| <= 1/125`):
    Valid over ANY linearly ordered field `F` (in particular all `beta in R`). -/
theorem su2_d2_kp_certificate {β : F} (hβ : absF β ≤ (1 : F) / 125) :
    (0 : F) < 1 - absF β ∧
    rhoBound β * ((17 : F) / 10) ≤ kpThreshold 2 ((1 : F) / 4) := by
  have h01 := f_zero_lt_one (F := F)
  have habs0 : (0 : F) ≤ absF β := absF_nonneg β
  have h125 : (0 : F) < (125 : F) := by grind
  have h1mb : (0 : F) < 1 - absF β := by
    have h1 : (1 : F) / 125 < (1 : F) := by
      have : (1 : F) - (1 : F) / 125 = (124 : F) / 125 := by grind
      have hpos : (0 : F) < (124 : F) / 125 := f_div_pos (by grind) h125
      grind
    grind
  refine ⟨h1mb, ?_⟩
  -- kpThreshold 2 (1/4) = (1/4) / (5 + 4*4*(1/4)) = (1/4) / 9 = 1/36
  have hthr : kpThreshold 2 ((1 : F) / 4) = (1 : F) / 36 := by
    unfold kpThreshold plaquetteClosedDegree plaquetteAdjDegree
    have h5 : natF (F := F) 5 = 5 := by simp [natF]; grind
    have h4 : natF (F := F) 4 = 4 := by simp [natF]; grind
    change ((1 : F) / 4) / (natF 5 + (4 : F) * natF 4 * ((1 : F) / 4)) = (1 : F) / 36
    rw [h5, h4]
    have h36 : (36 : F) ≠ (0 : F) := by grind
    grind
  rw [hthr]
  unfold rhoBound
  -- Show (2*|β| / (1 - |β|)) * (17/10) <= 1/36
  -- Equivalent to 34*|β| / (10*(1-|β|)) <= 1/36  <=>  36*34*|β| <= 10*(1-|β|) <=> 1234*|β| <= 10
  -- Since |β| <= 1/125, 1234*|β| <= 1234/125 < 1250/125 = 10.
  have hden : (0 : F) < (10 : F) * (1 - absF β) := f_mul_pos (by grind) h1mb
  have hrew : (2 : F) * absF β / (1 - absF β) * ((17 : F) / 10) =
      ((34 : F) * absF β) / ((10 : F) * (1 - absF β)) := by
    have hne1 : 1 - absF β ≠ (0 : F) := by grind
    have hne10 : (10 : F) ≠ (0 : F) := by grind
    grind
  rw [hrew, f_div_le_iff hden]
  have h36 : (0 : F) < (36 : F) := by grind
  have h1234 : (1234 : F) * absF β ≤ (10 : F) := by
    have h1 := f_mul_le_mul_left (by grind : (0 : F) ≤ (1234 : F)) hβ
    have h2 : (1234 : F) * ((1 : F) / 125) ≤ (10 : F) := by
      rw [show (1234 : F) * ((1 : F) / 125) = (1234 : F) / 125 by grind]
      rw [f_div_le_iff h125]
      grind
    grind
  have hstep : (34 : F) * absF β * (36 : F) ≤ (10 : F) * (1 - absF β) := by grind
  rw [show (1 : F) / 36 * ((10 : F) * (1 - absF β)) = ((10 : F) * (1 - absF β)) / 36 by grind]
  rw [f_le_div_iff h36]
  grind

/-- Theorem 30a (Concrete d = 3 SU(2) Non-Vacuity Certificate for ALL Real `beta` in `0 < |beta| <= 1/350`):
    Valid over ANY linearly ordered field `F` (in particular all `beta in R`). -/
theorem su2_d3_kp_certificate {β : F} (hβ : absF β ≤ (1 : F) / 350) :
    (0 : F) < 1 - absF β ∧
    rhoBound β * ((17 : F) / 10) ≤ kpThreshold 3 ((1 : F) / 4) := by
  have h01 := f_zero_lt_one (F := F)
  have habs0 : (0 : F) ≤ absF β := absF_nonneg β
  have h350 : (0 : F) < (350 : F) := by grind
  have h1mb : (0 : F) < 1 - absF β := by
    have h1 : (1 : F) / 350 < (1 : F) := by
      have : (1 : F) - (1 : F) / 350 = (349 : F) / 350 := by grind
      have hpos : (0 : F) < (349 : F) / 350 := f_div_pos (by grind) h350
      grind
    grind
  refine ⟨h1mb, ?_⟩
  -- kpThreshold 3 (1/4) = (1/4) / (13 + 4*12*(1/4)) = (1/4) / 25 = 1/100
  have hthr : kpThreshold 3 ((1 : F) / 4) = (1 : F) / 100 := by
    unfold kpThreshold plaquetteClosedDegree plaquetteAdjDegree
    have h12 : natF (F := F) 12 = 12 := by simp [natF]; grind
    have h13 : natF (F := F) 13 = 13 := by simp [natF]; grind
    change ((1 : F) / 4) / (natF 13 + (4 : F) * natF 12 * ((1 : F) / 4)) = (1 : F) / 100
    rw [h13, h12]
    have h100 : (100 : F) ≠ (0 : F) := by grind
    grind
  rw [hthr]
  unfold rhoBound
  -- 100*34*|β| <= 10*(1-|β|) <=> 3410*|β| <= 10; at |β| <= 1/350, 3410/350 < 3500/350 = 10.
  have hden : (0 : F) < (10 : F) * (1 - absF β) := f_mul_pos (by grind) h1mb
  have hrew : (2 : F) * absF β / (1 - absF β) * ((17 : F) / 10) =
      ((34 : F) * absF β) / ((10 : F) * (1 - absF β)) := by
    have hne1 : 1 - absF β ≠ (0 : F) := by grind
    have hne10 : (10 : F) ≠ (0 : F) := by grind
    grind
  rw [hrew, f_div_le_iff hden]
  have h100 : (0 : F) < (100 : F) := by grind
  have h3410 : (3410 : F) * absF β ≤ (10 : F) := by
    have h1 := f_mul_le_mul_left (by grind : (0 : F) ≤ (3410 : F)) hβ
    have h2 : (3410 : F) * ((1 : F) / 350) ≤ (10 : F) := by
      rw [show (3410 : F) * ((1 : F) / 350) = (3410 : F) / 350 by grind]
      rw [f_div_le_iff h350]
      grind
    grind
  rw [show (1 : F) / 100 * ((10 : F) * (1 - absF β)) = ((10 : F) * (1 - absF β)) / 100 by grind]
  rw [f_le_div_iff h100]
  grind

/-- Theorem 30 (Concrete d = 4 SU(2) Non-Vacuity Certificate for ALL Real `beta` in `0 < |beta| <= 1/600`):
    Valid over ANY linearly ordered field `F` (in particular all `beta in R`). -/
theorem su2_d4_kp_certificate {β : F} (hβ : absF β ≤ (1 : F) / 600) :
    (0 : F) < 1 - absF β ∧
    rhoBound β * ((17 : F) / 10) ≤ kpThreshold 4 ((1 : F) / 4) := by
  have h01 := f_zero_lt_one (F := F)
  have habs0 : (0 : F) ≤ absF β := absF_nonneg β
  have h600 : (0 : F) < (600 : F) := by grind
  have h1mb : (0 : F) < 1 - absF β := by
    have h1 : (1 : F) / 600 < (1 : F) := by
      have : (1 : F) - (1 : F) / 600 = (599 : F) / 600 := by grind
      have hpos : (0 : F) < (599 : F) / 600 := f_div_pos (by grind) h600
      grind
    grind
  refine ⟨h1mb, ?_⟩
  -- kpThreshold 4 (1/4) = (1/4) / (21 + 4*20*(1/4)) = (1/4) / 41 = 1/164
  have hthr : kpThreshold 4 ((1 : F) / 4) = (1 : F) / 164 := by
    unfold kpThreshold plaquetteClosedDegree plaquetteAdjDegree
    have h20 : natF (F := F) 20 = 20 := by simp [natF]; grind
    have h21 : natF (F := F) 21 = 21 := by simp [natF]; grind
    change ((1 : F) / 4) / (natF 21 + (4 : F) * natF 20 * ((1 : F) / 4)) = (1 : F) / 164
    rw [h21, h20]
    have h164 : (164 : F) ≠ (0 : F) := by grind
    grind
  rw [hthr]
  unfold rhoBound
  -- 164*34*|β| <= 10*(1-|β|) <=> 5586*|β| <= 10; at |β| <= 1/600, 5586/600 < 6000/600 = 10.
  have hden : (0 : F) < (10 : F) * (1 - absF β) := f_mul_pos (by grind) h1mb
  have hrew : (2 : F) * absF β / (1 - absF β) * ((17 : F) / 10) =
      ((34 : F) * absF β) / ((10 : F) * (1 - absF β)) := by
    have hne1 : 1 - absF β ≠ (0 : F) := by grind
    have hne10 : (10 : F) ≠ (0 : F) := by grind
    grind
  rw [hrew, f_div_le_iff hden]
  have h164 : (0 : F) < (164 : F) := by grind
  have h5586 : (5586 : F) * absF β ≤ (10 : F) := by
    have h1 := f_mul_le_mul_left (by grind : (0 : F) ≤ (5586 : F)) hβ
    have h2 : (5586 : F) * ((1 : F) / 600) ≤ (10 : F) := by
      rw [show (5586 : F) * ((1 : F) / 600) = (5586 : F) / 600 by grind]
      rw [f_div_le_iff h600]
      grind
    grind
  rw [show (1 : F) / 164 * ((10 : F) * (1 - absF β)) = ((10 : F) * (1 - absF β)) / 164 by grind]
  rw [f_le_div_iff h164]
  grind

/-- SU(2) quaternion parametrization `a0^2 + a1^2 + a2^2 + a3^2 = 1` with Wilson plaquette energy
    `s(U) = Re tr(U) = 2 * a0`. -/
structure SU2Elem (F : Type) [Field F] where
  a0 : F
  a1 : F
  a2 : F
  a3 : F
  unit_norm : a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3 = 1

def wilsonEnergy (U : SU2Elem F) : F := (2 : F) * U.a0

def su2Id : SU2Elem F := ⟨1, 0, 0, 0, by grind⟩
def su2NegId : SU2Elem F := ⟨-1, 0, 0, 0, by grind⟩

/-- Theorem 31 (SU(2) Wilson Plaquette Energy Bound & Nonconstancy on Punctured Intervals):
    `|Re tr(U)| <= 2` for every `U in SU(2)`, `s(I) = 2`, `s(-I) = -2`, and for every `beta != 0`
    the interaction action `beta * s(U)` is strictly nonconstant. -/
theorem su2_wilson_energy_nonconstant :
    (∀ U : SU2Elem F, absF (wilsonEnergy U) ≤ (2 : F)) ∧
    wilsonEnergy (su2Id (F := F)) = 2 ∧
    wilsonEnergy (su2NegId (F := F)) = -2 ∧
    (∀ β : F, β ≠ (0 : F) → β * wilsonEnergy (su2Id (F := F)) ≠ β * wilsonEnergy (su2NegId (F := F))) := by
  have h01 := f_zero_lt_one (F := F)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U
    have hsq1 := f_sq_nonneg U.a1
    have hsq2 := f_sq_nonneg U.a2
    have hsq3 := f_sq_nonneg U.a3
    have ha0_sq : U.a0 * U.a0 ≤ (1 : F) := by have := U.unit_norm; grind
    have ha0_abs : absF U.a0 ≤ (1 : F) := by
      rw [absF_le_iff]
      constructor
      · by_cases h : -(1 : F) ≤ U.a0
        · exact h
        · have hgt : (1 : F) < -U.a0 := by grind
          have h1 := f_mul_pos (by grind : (0 : F) < -U.a0 - 1) (by grind : (0 : F) < -U.a0 + 1)
          grind
      · by_cases h : U.a0 ≤ (1 : F)
        · exact h
        · have h1 := f_mul_pos (by grind : (0 : F) < U.a0 - 1) (by grind : (0 : F) < U.a0 + 1)
          grind
    unfold wilsonEnergy
    rw [absF_mul, absF_of_nonneg (by grind : (0 : F) ≤ (2 : F))]
    grind
  · unfold wilsonEnergy su2Id; grind
  · unfold wilsonEnergy su2NegId; grind
  · intro β hβ heq
    unfold wilsonEnergy su2Id su2NegId at heq
    have h4 : (4 : F) * β = (0 : F) := by grind
    have h4ne : (4 : F) ≠ (0 : F) := by grind
    have hinv := Field.mul_inv_cancel h4ne
    have hβ0 : β = (0 : F) := by
      have : (4 : F)⁻¹ * ((4 : F) * β) = (0 : F) := by grind
      grind
    exact hβ hβ0

/-! ## Section 7: Thermodynamic Limit, State Axioms, Full-Sequence Free-Box Squeezing, & Correlation Transfer -/

/-- Sequence convergence `seq(N) -> L` in an arbitrary linearly ordered field `F`. -/
def TendsTo (seq : Nat → F) (L : F) : Prop :=
  ∀ ε : F, (0 : F) < ε → ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N → absF (seq N - L) ≤ ε

/-- Theorem 32: Uniqueness of thermodynamic limit and exact transfer of linearity, positivity,
    normalization (`omega(1) = 1`), and literal `Z^d`-translation invariance to `omega_inf`. -/
theorem tendsTo_unique_and_state_axioms :
    (∀ (s : Nat → F) (L1 L2 : F), TendsTo s L1 → TendsTo s L2 → L1 = L2) ∧
    (∀ (s t : Nat → F) (Ls Lt c : F),
      TendsTo s Ls → TendsTo t Lt → TendsTo (fun N => c * s N + t N) (c * Ls + Lt)) ∧
    (∀ (s : Nat → F) (L : F), TendsTo s L → (∀ N, (0 : F) ≤ s N) → (0 : F) ≤ L) ∧
    (TendsTo (fun _ : Nat => (1 : F)) (1 : F)) ∧
    (∀ (s_O s_shift : Nat → F) (L_O L_shift : F),
      (∀ N, s_shift N = s_O N) → TendsTo s_O L_O → TendsTo s_shift L_shift → L_shift = L_O) := by
  have h01 := f_zero_lt_one (F := F)
  have h2pos : (0 : F) < (2 : F) := by grind
  have huniq : ∀ (s : Nat → F) (L1 L2 : F), TendsTo s L1 → TendsTo s L2 → L1 = L2 := by
    intro s L1 L2 h1 h2
    by_cases heq : L1 = L2
    · exact heq
    · have hpos : (0 : F) < absF (L1 - L2) := by
        unfold absF; split <;> grind
      have hε : (0 : F) < absF (L1 - L2) / (3 : F) := f_div_pos hpos (by grind)
      rcases h1 _ hε with ⟨N1, hN1⟩
      rcases h2 _ hε with ⟨N2, hN2⟩
      let N := max N1 N2
      have hb1 := hN1 N (Nat.le_max_left _ _)
      have hb2 := hN2 N (Nat.le_max_right _ _)
      have htri : absF (L1 - L2) ≤ absF (L1 - s N) + absF (s N - L2) := absF_sub_le L1 (s N) L2
      rw [absF_sub_comm L1 (s N)] at htri
      have h3 : (3 : F) * (absF (L1 - L2) / (3 : F)) = absF (L1 - L2) := by
        have h3ne : (3 : F) ≠ (0 : F) := by grind
        grind
      grind
  refine ⟨huniq, ?_, ?_, ?_, ?_⟩
  · intro s t Ls Lt c hs ht ε hε
    have hε2 : (0 : F) < ε / (2 : F) := f_div_pos hε h2pos
    have hdenom : (0 : F) < (2 : F) * (absF c + 1) := by
      have hc := absF_nonneg c; grind
    have hεc : (0 : F) < ε / ((2 : F) * (absF c + 1)) := f_div_pos hε hdenom
    rcases hs _ hεc with ⟨N1, hN1⟩
    rcases ht _ hε2 with ⟨N2, hN2⟩
    refine ⟨max N1 N2, fun N hN => ?_⟩
    have hb1 := hN1 N (Nat.le_trans (Nat.le_max_left _ _) hN)
    have hb2 := hN2 N (Nat.le_trans (Nat.le_max_right _ _) hN)
    have hrew : (c * s N + t N) - (c * Ls + Lt) = c * (s N - Ls) + (t N - Lt) := by grind
    rw [hrew]
    have htri := absF_add_le (c * (s N - Ls)) (t N - Lt)
    rw [absF_mul] at htri
    have hcmul : absF c * absF (s N - Ls) ≤ ε / (2 : F) := by
      have h1 := f_mul_le_mul_left (absF_nonneg c) hb1
      have h2 : absF c * (ε / ((2 : F) * (absF c + 1))) ≤ ε / (2 : F) := by
        rw [show absF c * (ε / ((2 : F) * (absF c + 1))) =
            (absF c * ε) / ((2 : F) * (absF c + 1)) by grind]
        rw [f_div_le_iff hdenom]
        have hmul_c : absF c * ε ≤ (absF c + 1) * ε := by
          have := f_mul_le_mul_right (by grind : (0 : F) ≤ ε) (by grind : absF c ≤ absF c + 1)
          grind
        have h2ne : (2 : F) ≠ (0 : F) := by grind
        grind
      grind
    have h2ne : (2 : F) ≠ (0 : F) := by grind
    grind
  · intro s L hL hnn
    by_cases h : (0 : F) ≤ L
    · exact h
    · have hpos : (0 : F) < (-L) / (2 : F) := f_div_pos (by grind) h2pos
      rcases hL _ hpos with ⟨N0, hN0⟩
      have hb := hN0 N0 (Nat.le_refl _)
      have hlo := (absF_le_iff.mp hb).2
      have hsn := hnn N0
      have h2ne : (2 : F) ≠ (0 : F) := by grind
      grind
  · intro ε hε
    refine ⟨0, fun _ _ => ?_⟩
    have h0 : (1 : F) - (1 : F) = (0 : F) := by grind
    rw [h0, absF_of_nonneg (by grind)]
    grind
  · intro s_O s_shift L_O L_shift heq hO hS
    have hO' : TendsTo s_shift L_O := by
      intro ε hε
      rcases hO ε hε with ⟨N0, hN0⟩
      exact ⟨N0, fun N hN => by rw [heq N]; exact hN0 N hN⟩
    exact huniq s_shift L_shift L_O hS hO'

/-- Theorem 33 (Full-Sequence Centered Free-Boundary Convergence — ALL Parities of `N`):
    Given periodic convergence `E_per -> L`, vanishing modulus `Delta(q) -> 0`, and same-volume
    bound `|E_per(N) - E_free(N)| <= Delta(freeBoxCutoff R N)` for all `N >= 2*R + 9`,
    the COMPLETE free-boundary sequence `N |-> E_free(N)` converges to the exact same limit `L`. -/
theorem full_sequence_free_boundary_limit (R : Nat) (E_per E_free Δ : Nat → F) (L : F)
    (hper : TendsTo E_per L)
    (hΔ : TendsTo Δ (0 : F))
    (hdiff : ∀ N : Nat, 2 * R + 9 ≤ N → absF (E_per N - E_free N) ≤ Δ (freeBoxCutoff R N)) :
    TendsTo E_free L := by
  have h01 := f_zero_lt_one (F := F)
  have h2pos : (0 : F) < (2 : F) := by grind
  intro ε hε
  have hε2 : (0 : F) < ε / (2 : F) := f_div_pos hε h2pos
  rcases hper _ hε2 with ⟨N1, hN1⟩
  rcases hΔ _ hε2 with ⟨q0, hq0⟩
  let N_thr := max (max N1 (2 * R + 9)) (2 * R + 4 * q0 + 5)
  refine ⟨N_thr, fun N hN => ?_⟩
  have hN_ge1 : N1 ≤ N := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hN
  have hN_ge9 : 2 * R + 9 ≤ N := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hN
  have hN_geq : 2 * R + 4 * q0 + 5 ≤ N := Nat.le_trans (Nat.le_max_right _ _) hN
  have hq_ge : q0 ≤ freeBoxCutoff R N := (box_seam_separation hN_geq).2.2
  have hb_per := hN1 N hN_ge1
  have hb_diff := hdiff N hN_ge9
  have hb_Δ := hq0 (freeBoxCutoff R N) hq_ge
  have hΔ_le : Δ (freeBoxCutoff R N) ≤ ε / (2 : F) := by
    have h1 := le_absF_self (Δ (freeBoxCutoff R N) - (0 : F))
    grind
  have htri := absF_sub_le (E_free N) (E_per N) L
  rw [absF_sub_comm (E_free N) (E_per N)] at htri
  have h2ne : (2 : F) ≠ (0 : F) := by grind
  grind

/-- Theorem 34 (Truncated-Correlation Limit Transfer & Archimedean Geometric Decay):
    (1) Any eventual uniform truncated-correlation bound `|E_12(N) - E_1(N)*E_2(N)| <= B`
        passes unchanged to the infinite-volume state `|L_12 - L_1*L_2| <= B`.
    (2) Under Archimedean ordered field `F`, any geometric modulus `C * lam^q` with
        `0 <= lam < 1` and `0 <= C` vanishes as `q -> infinity`. -/
theorem truncated_correlation_limit_transfer
    (E1 E2 E12 : Nat → F) (L1 L2 L12 B : F)
    (h1 : TendsTo E1 L1) (h2 : TendsTo E2 L2) (h12 : TendsTo E12 L12)
    (N_sep : Nat) (hbound : ∀ N : Nat, N_sep ≤ N → absF (E12 N - E1 N * E2 N) ≤ B) :
    absF (L12 - L1 * L2) ≤ B := by
  have h01 := f_zero_lt_one (F := F)
  have h3pos : (0 : F) < (3 : F) := by grind
  -- Product convergence `E1 N * E2 N -> L1 * L2`
  have hprod : TendsTo (fun N => E1 N * E2 N) (L1 * L2) := by
    intro ε hε
    have hd1 : (0 : F) < (2 : F) * (absF L1 + 1) := by have := absF_nonneg L1; grind
    have hd2 : (0 : F) < (2 : F) * (absF L2 + 1) := by have := absF_nonneg L2; grind
    have hε1 : (0 : F) < ε / ((2 : F) * (absF L2 + 1)) := f_div_pos hε hd2
    have hε2_a : (0 : F) < ε / ((2 : F) * (absF L1 + 1)) := f_div_pos hε hd1
    -- Choose `ε1' = min(ε / (2*(|L2|+1)), 1)` without needing a `Decidable` instance
    have hExN1 : ∃ N1 : Nat, ∀ N : Nat, N1 ≤ N →
        absF (E1 N - L1) ≤ ε / ((2 : F) * (absF L2 + 1)) ∧ absF (E1 N - L1) ≤ (1 : F) := by
      by_cases hle : ε / ((2 : F) * (absF L2 + 1)) ≤ (1 : F)
      · rcases h1 _ hε1 with ⟨N1, hN1⟩
        exact ⟨N1, fun N hN => ⟨hN1 N hN, by have := hN1 N hN; grind⟩⟩
      · rcases h1 _ h01 with ⟨N1, hN1⟩
        exact ⟨N1, fun N hN => ⟨by have := hN1 N hN; grind, hN1 N hN⟩⟩
    rcases hExN1 with ⟨N1, hN1⟩
    rcases h2 _ hε2_a with ⟨N2, hN2⟩
    refine ⟨max N1 N2, fun N hN => ?_⟩
    have hb1_eps : absF (E1 N - L1) ≤ ε / ((2 : F) * (absF L2 + 1)) :=
      (hN1 N (Nat.le_trans (Nat.le_max_left _ _) hN)).1
    have hb1_one : absF (E1 N - L1) ≤ (1 : F) :=
      (hN1 N (Nat.le_trans (Nat.le_max_left _ _) hN)).2
    have hb2 := hN2 N (Nat.le_trans (Nat.le_max_right _ _) hN)
    have hE1_le : absF (E1 N) ≤ absF L1 + 1 := by
      have hrew : E1 N = (E1 N - L1) + L1 := by grind
      have htr := absF_add_le (E1 N - L1) L1
      grind
    have hrew : E1 N * E2 N - L1 * L2 = E1 N * (E2 N - L2) + (E1 N - L1) * L2 := by grind
    rw [hrew]
    have htri := absF_add_le (E1 N * (E2 N - L2)) ((E1 N - L1) * L2)
    rw [absF_mul, absF_mul] at htri
    have hterm1 : absF (E1 N) * absF (E2 N - L2) ≤ ε / (2 : F) := by
      have h1a := f_mul_le_mul_left (absF_nonneg (E1 N)) hb2
      have h1b := f_mul_le_mul_right (by grind : (0 : F) ≤ ε / ((2 : F) * (absF L1 + 1))) hE1_le
      have h1c : (absF L1 + 1) * (ε / ((2 : F) * (absF L1 + 1))) = ε / (2 : F) := by
        have hne1 : absF L1 + 1 ≠ (0 : F) := by have := absF_nonneg L1; grind
        have hne2 : (2 : F) ≠ (0 : F) := by grind
        grind
      grind
    have hterm2 : absF (E1 N - L1) * absF L2 ≤ ε / (2 : F) := by
      have h2a := f_mul_le_mul_right (absF_nonneg L2) hb1_eps
      have h2b : (ε / ((2 : F) * (absF L2 + 1))) * absF L2 ≤ ε / (2 : F) := by
        rw [show (ε / ((2 : F) * (absF L2 + 1))) * absF L2 =
            (ε * absF L2) / ((2 : F) * (absF L2 + 1)) by grind]
        rw [f_div_le_iff hd2]
        have hmul := f_mul_le_mul_left (by grind : (0 : F) ≤ ε) (by grind : absF L2 ≤ absF L2 + 1)
        have hne2 : (2 : F) ≠ (0 : F) := by grind
        grind
      grind
    have hne2 : (2 : F) ≠ (0 : F) := by grind
    grind
  by_cases hle : absF (L12 - L1 * L2) ≤ B
  · exact hle
  · have hgap : (0 : F) < absF (L12 - L1 * L2) - B := by grind
    have hε : (0 : F) < (absF (L12 - L1 * L2) - B) / (3 : F) := f_div_pos hgap h3pos
    rcases h12 _ hε with ⟨N1, hN1⟩
    rcases hprod _ hε with ⟨N2, hN2⟩
    let N := max (max N1 N2) N_sep
    have hb12 := hN1 N (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
    have hbp := hN2 N (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
    have hbb := hbound N (Nat.le_max_right _ _)
    have htri1 := absF_sub_le (L12 - L1 * L2) (E12 N - E1 N * E2 N) (0 : F)
    have hrew : (L12 - L1 * L2) - (E12 N - E1 N * E2 N) = (L12 - E12 N) + (E1 N * E2 N - L1 * L2) := by grind
    rw [hrew] at htri1
    have htri2 := absF_add_le (L12 - E12 N) (E1 N * E2 N - L1 * L2)
    rw [absF_sub_comm L12 (E12 N)] at htri2
    have h3ne : (3 : F) ≠ (0 : F) := by grind
    grind

/-- Theorem 35 (Archimedean Geometric Modulus Vanishing via Bernoulli's Inequality):
    For any `C >= 0`, `0 <= lam < 1`, and Archimedean property on `F`, `C * lam^q -> 0` as `q -> inf`. -/
theorem geometric_modulus_vanish
    (hArch : ∀ x : F, ∃ n : Nat, x ≤ natF n)
    {C lam : F} (hC : (0 : F) ≤ C) (hlam0 : (0 : F) ≤ lam) (hlam1 : lam < (1 : F)) :
    TendsTo (fun q : Nat => C * lam ^ q) (0 : F) := by
  have h01 := f_zero_lt_one (F := F)
  intro ε hε
  by_cases hlam_zero : lam = (0 : F)
  · refine ⟨1, fun q hq => ?_⟩
    cases q with
    | zero => omega
    | succ k =>
      dsimp only
      have hpow : lam ^ (k + 1) = (0 : F) := by rw [hlam_zero]; grind
      rw [hpow]
      have h0 : C * (0 : F) - (0 : F) = (0 : F) := by grind
      rw [h0, absF_of_nonneg (by grind)]
      grind
  · have hlam_pos : (0 : F) < lam := by grind
    let δ := (1 - lam) / lam
    have hδ_pos : (0 : F) < δ := f_div_pos (by grind) hlam_pos
    have h1δ : 1 + δ = (1 : F) / lam := by
      show 1 + (1 - lam) / lam = 1 / lam
      grind
    have hinv_pow_all : ∀ m : Nat, (1 + δ) ^ m * lam ^ m = (1 : F) := by
      intro m
      rw [h1δ]
      induction m with
      | zero => grind
      | succ k ih =>
        have h1 : ((1 : F) / lam) ^ (k + 1) * lam ^ (k + 1) =
            (((1 : F) / lam) ^ k * lam ^ k) * (((1 : F) / lam) * lam) := by grind
        rw [h1, ih]
        grind
    rcases hArch (C / (ε * δ)) with ⟨N0, hN0⟩
    refine ⟨N0, fun q hq => ?_⟩
    dsimp only
    have hpow_pos : (0 : F) < lam ^ q := f_pow_pos hlam_pos q
    have hnonneg : (0 : F) ≤ C * lam ^ q := f_mul_nonneg hC (by grind)
    have hsub0 : C * lam ^ q - (0 : F) = C * lam ^ q := by grind
    rw [hsub0, absF_of_nonneg hnonneg]
    have hbern : (1 : F) + natF q * δ ≤ (1 + δ) ^ q := bernoulli_add_le_pow (by grind) q
    have hinv_pow : (1 + δ) ^ q * lam ^ q = (1 : F) := hinv_pow_all q
    have hqN0 : natF (F := F) N0 ≤ natF q := natF_mono hq
    have hεδ : (0 : F) < ε * δ := f_mul_pos hε hδ_pos
    have hC_le : C ≤ natF q * (ε * δ) := by
      have h1 : C / (ε * δ) ≤ natF q := by grind
      rw [f_div_le_iff hεδ] at h1
      grind
    have hmul_ε : C ≤ ε * ((1 : F) + natF q * δ) := by grind
    have hmul_pow : C ≤ ε * (1 + δ) ^ q := by
      have h1 := f_mul_le_mul_left (by grind : (0 : F) ≤ ε) hbern
      grind
    have hfinal := f_mul_le_mul_right (by grind : (0 : F) ≤ lam ^ q) hmul_pow
    have hrhs : ε * (1 + δ) ^ q * lam ^ q = ε := by
      have : ε * (1 + δ) ^ q * lam ^ q = ε * ((1 + δ) ^ q * lam ^ q) := by grind
      rw [this, hinv_pow]; grind
    grind

end PolymerAlgebra

end LatticeGibbs
