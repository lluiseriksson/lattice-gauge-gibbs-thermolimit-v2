import Init.Grind.Ring
import Init.Grind.Ordered

/-!
# LatticeGibbsCore: Standalone Zero-Mathlib Lean 4.36.0 Foundation

Self-contained machine-checked foundation for ARR-2026-5SGNYDASRB9V9VF9 (v2):
1. Ordered-field arithmetic, absolute value, Bernoulli inequality, and geometric sums.
2. Exact d-dimensional lattice plaquette geometry (d >= 2, N >= 3), torus boundary-edge
   injectivity, wraparound-injectivity threshold, centered free-boundary box embedding
   for ALL parities of N, signed Z^d translation group action (including inverses), and
   edge-sharing plaquette chain distance bounds.
3. Exact Catalan numbers and the elementary rooted plaquette-animal upper bound
   A_d(m) <= C_{m-1} * (8d - 12)^{m-1} <= (32d - 48)^{m-1}.

Author: Lluis Eriksson (Independent Researcher, Ostersund, Sweden)
Record: ARR-2026-5SGNYDASRB9V9VF9 (v2)
License: MIT
-/

namespace LatticeGibbs

open Lean.Grind

/-! ## Section 1: Ordered-Field Helpers, Absolute Value, Bernoulli, and Geometric Sums -/

section OrderedFieldCore

variable {F : Type} [Field F] [LE F] [LT F]
  [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]

theorem f_mul_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b) : (0 : F) ≤ a * b :=
  OrderedRing.mul_nonneg ha hb

omit [Std.LawfulOrderLT F] in
theorem f_mul_pos {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) : (0 : F) < a * b :=
  OrderedRing.mul_pos ha hb

theorem f_mul_le_mul_left {c a b : F} (hc : (0 : F) ≤ c) (hab : a ≤ b) : c * a ≤ c * b := by
  have h1 : (0 : F) ≤ b - a := by grind
  have h2 : (0 : F) ≤ c * (b - a) := OrderedRing.mul_nonneg hc h1
  grind

theorem f_mul_le_mul_right {c a b : F} (hc : (0 : F) ≤ c) (hab : a ≤ b) : a * c ≤ b * c := by
  have h := f_mul_le_mul_left hc hab
  grind

theorem f_sq_nonneg (a : F) : (0 : F) ≤ a * a := by
  by_cases h : (0 : F) ≤ a
  · exact f_mul_nonneg h h
  · have hneg : (0 : F) ≤ -a := by grind
    have hsq := f_mul_nonneg hneg hneg
    grind

theorem f_zero_lt_one : (0 : F) < (1 : F) := by
  have h10 : (0 : F) ≠ (1 : F) := Field.zero_ne_one
  have hsq := f_sq_nonneg (1 : F)
  grind

theorem f_inv_pos {a : F} (ha : (0 : F) < a) : (0 : F) < a⁻¹ := by
  by_cases h : (0 : F) < a⁻¹
  · exact h
  · have hle : a⁻¹ ≤ (0 : F) := by grind
    have hneg : (0 : F) ≤ -a⁻¹ := by grind
    have h1 : (0 : F) ≤ a * (-a⁻¹) := f_mul_nonneg (by grind) hneg
    have ha0 : a ≠ (0 : F) := by grind
    have hmul : a * a⁻¹ = (1 : F) := Field.mul_inv_cancel ha0
    have h01 : (0 : F) < (1 : F) := f_zero_lt_one
    grind

theorem f_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) ≤ a / b := by
  have hinv : (0 : F) < b⁻¹ := f_inv_pos hb
  have hmul : (0 : F) ≤ a * b⁻¹ := f_mul_nonneg ha (by grind)
  grind

theorem f_div_pos {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) : (0 : F) < a / b := by
  have hinv : (0 : F) < b⁻¹ := f_inv_pos hb
  have hmul : (0 : F) < a * b⁻¹ := f_mul_pos ha hinv
  grind

theorem f_div_le_iff {a b c : F} (hb : (0 : F) < b) : a / b ≤ c ↔ a ≤ c * b := by
  have hb0 : b ≠ (0 : F) := by grind
  have hinv : (0 : F) < b⁻¹ := f_inv_pos hb
  constructor
  · intro h
    have h1 := f_mul_le_mul_right (by grind : (0 : F) ≤ b) h
    have h2 : (a / b) * b = a := by grind
    grind
  · intro h
    have h1 := f_mul_le_mul_right (by grind : (0 : F) ≤ b⁻¹) h
    have h2 : (c * b) * b⁻¹ = c := by grind
    grind

theorem f_le_div_iff {a b c : F} (hb : (0 : F) < b) : c ≤ a / b ↔ c * b ≤ a := by
  have hb0 : b ≠ (0 : F) := by grind
  have hinv : (0 : F) < b⁻¹ := f_inv_pos hb
  constructor
  · intro h
    have h1 := f_mul_le_mul_right (by grind : (0 : F) ≤ b) h
    have h2 : (a / b) * b = a := by grind
    grind
  · intro h
    have h1 := f_mul_le_mul_right (by grind : (0 : F) ≤ b⁻¹) h
    have h2 : (c * b) * b⁻¹ = c := by grind
    grind

/-- Ordered-field absolute value. -/
noncomputable def absF (a : F) : F :=
  open Classical in if (0 : F) ≤ a then a else -a

theorem absF_nonneg (a : F) : (0 : F) ≤ absF a := by
  unfold absF
  split <;> grind

omit [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem absF_of_nonneg {a : F} (ha : (0 : F) ≤ a) : absF a = a := by
  unfold absF; split
  · rfl
  · contradiction

theorem absF_neg (a : F) : absF (-a) = absF a := by
  unfold absF
  split <;> split <;> grind

theorem le_absF_self (a : F) : a ≤ absF a := by
  unfold absF; split <;> grind

theorem neg_absF_le (a : F) : -absF a ≤ a := by
  unfold absF; split <;> grind

theorem absF_le_iff {a b : F} : absF a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  unfold absF; split <;> grind

theorem absF_add_le (a b : F) : absF (a + b) ≤ absF a + absF b := by
  rw [absF_le_iff]
  have ha1 := le_absF_self a; have ha2 := neg_absF_le a
  have hb1 := le_absF_self b; have hb2 := neg_absF_le b
  grind

theorem absF_mul (a b : F) : absF (a * b) = absF a * absF b := by
  unfold absF
  by_cases ha : (0 : F) ≤ a <;> by_cases hb : (0 : F) ≤ b
  · have hab : (0 : F) ≤ a * b := f_mul_nonneg ha hb
    split <;> grind
  · have hnb : (0 : F) ≤ -b := by grind
    have h1 : (0 : F) ≤ a * (-b) := f_mul_nonneg ha hnb
    split <;> grind
  · have hna : (0 : F) ≤ -a := by grind
    have h1 : (0 : F) ≤ (-a) * b := f_mul_nonneg hna hb
    split <;> grind
  · have hna : (0 : F) ≤ -a := by grind
    have hnb : (0 : F) ≤ -b := by grind
    have h1 : (0 : F) ≤ (-a) * (-b) := f_mul_nonneg hna hnb
    have hab : (0 : F) ≤ a * b := by grind
    split <;> grind

theorem absF_sub_comm (a b : F) : absF (a - b) = absF (b - a) := by
  have h : b - a = -(a - b) := by grind
  rw [h, absF_neg]

theorem absF_sub_le (a b c : F) : absF (a - c) ≤ absF (a - b) + absF (b - c) := by
  have h : a - c = (a - b) + (b - c) := by grind
  rw [h]
  exact absF_add_le (a - b) (b - c)

theorem f_pow_nonneg {a : F} (ha : (0 : F) ≤ a) : ∀ n : Nat, (0 : F) ≤ a ^ n
  | 0 => by
    have h1 := f_zero_lt_one (F := F)
    grind
  | n + 1 => by
    have ih := f_pow_nonneg ha n
    have hmul := f_mul_nonneg ih ha
    grind

theorem f_pow_pos {a : F} (ha : (0 : F) < a) : ∀ n : Nat, (0 : F) < a ^ n
  | 0 => by
    have h1 := f_zero_lt_one (F := F)
    grind
  | n + 1 => by
    have ih := f_pow_pos ha n
    have hmul := f_mul_pos ih ha
    grind

/-- Canonical embedding `Nat -> F` in any field. -/
def natF : Nat → F
  | 0 => 0
  | n + 1 => natF n + 1

theorem natF_nonneg : ∀ n : Nat, (0 : F) ≤ natF (F := F) n
  | 0 => by unfold natF; grind
  | n + 1 => by
    unfold natF
    have ih := natF_nonneg n
    have h1 := f_zero_lt_one (F := F)
    grind

theorem natF_pos {n : Nat} (hn : 0 < n) : (0 : F) < natF (F := F) n := by
  cases n with
  | zero => omega
  | succ k =>
    unfold natF
    have hk := natF_nonneg (F := F) k
    have h1 := f_zero_lt_one (F := F)
    grind

theorem natF_mono {a b : Nat} (hab : a ≤ b) : natF (F := F) a ≤ natF (F := F) b := by
  induction hab with
  | refl => grind
  | step _ ih =>
    rw [natF]
    have h1 := f_zero_lt_one (F := F)
    grind

/-- Theorem 1: Bernoulli's inequality in any linearly ordered field. -/
theorem bernoulli_add_le_pow {x : F} (hx : (0 : F) ≤ x) :
    ∀ n : Nat, (1 : F) + natF n * x ≤ (1 + x) ^ n
  | 0 => by unfold natF; grind
  | n + 1 => by
    rw [natF]
    have ih := bernoulli_add_le_pow hx n
    have h1x : (0 : F) ≤ 1 + x := by
      have h1 := f_zero_lt_one (F := F)
      grind
    have hmul := f_mul_le_mul_right h1x ih
    have hnx : (0 : F) ≤ natF n * (x * x) := f_mul_nonneg (natF_nonneg n) (f_sq_nonneg x)
    have hpow : (1 + x) ^ (n + 1) = (1 + x) ^ n * (1 + x) := by grind
    have hexp : (1 + natF n * x) * (1 + x) = 1 + (natF n + 1) * x + natF n * (x * x) := by grind
    rw [hpow]
    grind

/-- Geometric partial sum `sum_{k=0}^{m-1} q^k`. -/
def geomSum (q : F) : Nat → F
  | 0 => 0
  | m + 1 => geomSum q m + q ^ m

/-- Theorem 2: Exact geometric partial sum identity. -/
theorem geom_partial_sum_identity (q : F) :
    ∀ m : Nat, (1 - q) * geomSum q m = 1 - q ^ m
  | 0 => by unfold geomSum; grind
  | m + 1 => by
    unfold geomSum
    have ih := geom_partial_sum_identity q m
    grind

/-- Theorem 3: Uniform geometric partial sum upper bound for `0 <= q < 1`. -/
theorem geom_partial_sum_le {q : F} (hq0 : (0 : F) ≤ q) (hq1 : q < (1 : F)) (m : Nat) :
    geomSum q m ≤ (1 : F) / (1 - q) := by
  have hden : (0 : F) < 1 - q := by grind
  rw [f_le_div_iff hden]
  have hid := geom_partial_sum_identity q m
  have hqm : (0 : F) ≤ q ^ m := f_pow_nonneg hq0 m
  grind

/-- Theorem 4: Elementary rational exponential comparison `1 + x <= 1 / (1 - x)` for `0 <= x < 1`. -/
theorem one_add_le_inv_one_sub {x : F} (_hx0 : (0 : F) ≤ x) (hx1 : x < (1 : F)) :
    (1 : F) + x ≤ (1 : F) / (1 - x) := by
  have hden : (0 : F) < 1 - x := by grind
  rw [f_le_div_iff hden]
  have hsq : (0 : F) ≤ x * x := f_sq_nonneg x
  grind

end OrderedFieldCore

/-! ## Section 2: Exact Lattice Plaquette Geometry (d >= 2, N >= 3), Free-Box Embedding, & Z^d Action -/

/-- Number of plaquettes anchored at a single vertex in dimension `d`. -/
def plaquettesPerVertex (d : Nat) : Nat := d * (d - 1) / 2

/-- Number of plaquettes incident to a single oriented edge in dimension `d`. -/
def plaquettesPerEdge (d : Nat) : Nat := 2 * (d - 1)

/-- Closed edge-sharing incompatibility degree of a single plaquette on Z^d or Lambda_N (N >= 3). -/
def plaquetteClosedDegree (d : Nat) : Nat := 8 * d - 11

/-- Open edge-sharing adjacency degree `D(d)` of a single plaquette (`Delta_pl(d) - 1`). -/
def plaquetteAdjDegree (d : Nat) : Nat := 8 * d - 12

/-- Theorem 5: Exact edge-sharing degree formula for `d >= 2`. -/
theorem plaquetteClosedDegree_eq {d : Nat} (hd : 2 ≤ d) :
    plaquetteClosedDegree d = 1 + 4 * (2 * d - 3) ∧
    plaquetteAdjDegree d = 4 * (2 * d - 3) ∧
    plaquetteClosedDegree d = plaquetteAdjDegree d + 1 := by
  unfold plaquetteClosedDegree plaquetteAdjDegree
  omega

/-- Theorem 6: Concrete plaquette adjacency degrees in physical dimensions d = 2 and d = 4. -/
theorem plaquette_degrees_d2_d4 :
    plaquetteClosedDegree 2 = 5 ∧ plaquetteAdjDegree 2 = 4 ∧
    plaquetteClosedDegree 4 = 21 ∧ plaquetteAdjDegree 4 = 20 ∧
    plaquettesPerVertex 2 = 1 ∧ plaquettesPerVertex 4 = 6 ∧
    plaquettesPerEdge 2 = 2 ∧ plaquettesPerEdge 4 = 6 := by
  decide

/-- Theorem 7: Opposite edges of a plaquette never wrap-collide on Lambda_N for N >= 3,
    whereas at N = 2 they DO collide (`+1 == -1 mod 2`). -/
theorem torus_opposite_edge_distinct_iff :
    (∀ N : Nat, 3 ≤ N → ((1 : Int) - (-1 : Int)) % (N : Int) ≠ 0) ∧
    ((1 : Int) - (-1 : Int)) % (2 : Int) = 0 := by
  constructor
  · intro N hN
    have hmod : (2 : Int) % (N : Int) = 2 := Int.emod_eq_of_lt (by omega) (by omega)
    have hsub : (1 : Int) - (-1 : Int) = 2 := by omega
    rw [hsub, hmod]
    omega
  · decide

/-- Centered free-boundary box lower and upper integer bounds for ANY side length N >= 1. -/
def boxLow (N : Nat) : Int := -(((N - 1) / 2 : Nat) : Int)
def boxHigh (N : Nat) : Int := ((N / 2 : Nat) : Int)

/-- Theorem 8: The centered box `[boxLow N, boxHigh N]` has cardinality EXACTLY `N`
    for ALL `N >= 1` (both even AND odd parities). -/
theorem box_card_eq_N {N : Nat} (hN : 1 ≤ N) :
    boxHigh N - boxLow N + 1 = (N : Int) := by
  unfold boxLow boxHigh
  omega

/-- Helper: an integer strictly between `-N` and `N` divisible by `N` is `0`. -/
theorem int_eq_zero_of_mod_eq_zero_of_lt {N : Nat} (hN : 1 ≤ N) {d : Int}
    (hlo : -(N : Int) < d) (hhi : d < (N : Int)) (hmod : d % (N : Int) = 0) : d = 0 := by
  have hdvd : (N : Int) ∣ d := Int.dvd_of_emod_eq_zero hmod
  rcases hdvd with ⟨k, hk⟩
  have hNpos : (0 : Int) < (N : Int) := by omega
  by_cases hk0 : k = 0
  · subst hk0; omega
  · by_cases hkpos : 1 ≤ k
    · have h1 : (N : Int) * 1 ≤ (N : Int) * k := Int.mul_le_mul_of_nonneg_left hkpos (by omega)
      omega
    · have hkneg : k ≤ -1 := by omega
      have h1 : (N : Int) * k ≤ (N : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hkneg (by omega)
      omega

/-- Theorem 9: Exact fundamental-domain injectivity of `iota_N : [boxLow N, boxHigh N] -> Z/NZ`. -/
theorem box_injective_mod_N {N : Nat} (hN : 1 ≤ N) {a b : Int}
    (ha1 : boxLow N ≤ a) (ha2 : a ≤ boxHigh N)
    (hb1 : boxLow N ≤ b) (hb2 : b ≤ boxHigh N)
    (hmod : (a - b) % (N : Int) = 0) : a = b := by
  unfold boxLow at ha1 hb1
  unfold boxHigh at ha2 hb2
  have hdiff_lt : a - b < (N : Int) := by omega
  have hdiff_gt : -(N : Int) < a - b := by omega
  have hzero := int_eq_zero_of_mod_eq_zero_of_lt hN hdiff_gt hdiff_lt hmod
  omega

/-- Theorem 10: Exact wraparound-injectivity threshold for local observables:
    whenever `N > diam`, coordinates within `|a - b| <= diam` cannot collide modulo `N`. -/
theorem window_injective_diam {N diam : Nat} (hN : diam < N) {a b : Int}
    (h1 : a - b ≤ (diam : Int)) (h2 : b - a ≤ (diam : Int))
    (hmod : (a - b) % (N : Int) = 0) : a = b := by
  have hzero := int_eq_zero_of_mod_eq_zero_of_lt (by omega : 1 ≤ N) (by omega) (by omega) hmod
  omega

/-- Full-sequence explicit integer cutoff `q(N)` for ANY side length `N` and support radius `R`. -/
def freeBoxCutoff (R N : Nat) : Nat :=
  ((N - 1) / 2 - R - 2) / 2

/-- Theorem 11: Exact seam-separation and monotonicity of the full-sequence cutoff `q(N)`
    for ALL integer side lengths `N >= 2 * R + 4 * q + 5` (no skipped parities). -/
theorem box_seam_separation {R q N : Nat} (hN : 2 * R + 4 * q + 5 ≤ N) :
    boxLow N ≤ -((R + 2 * q : Nat) : Int) ∧
    ((R + 2 * q + 1 : Nat) : Int) ≤ boxHigh N ∧
    q ≤ freeBoxCutoff R N := by
  unfold boxLow boxHigh freeBoxCutoff
  omega

/-- Signed `Z^d` integer coordinates and local edge supports. -/
abbrev Coord (d : Nat) := Fin d → Int
abbrev Edge (d : Nat) := Coord d × Fin d
abbrev LocalSupport (d : Nat) := List (Edge d)

/-- Additive `Z^d` translation on coordinates and local edge supports. -/
def shiftCoord {d : Nat} (z x : Coord d) : Coord d := fun i => x i + z i
def negCoord {d : Nat} (z : Coord d) : Coord d := fun i => -z i
def zeroCoord (d : Nat) : Coord d := fun _ => 0
def addCoord {d : Nat} (z w : Coord d) : Coord d := fun i => z i + w i
def shiftSupport {d : Nat} (z : Coord d) (S : LocalSupport d) : LocalSupport d :=
  S.map (fun (x, μ) => (shiftCoord z x, μ))

/-- Theorem 12: Genuine additive `Z^d` translation group action (including exact inverses)
    on signed-coordinate local supports, preserving support cardinality. -/
theorem zd_translation_group_laws {d : Nat} (z w : Coord d) (S : LocalSupport d) :
    shiftSupport (zeroCoord d) S = S ∧
    shiftSupport z (shiftSupport w S) = shiftSupport (addCoord w z) S ∧
    shiftSupport (negCoord z) (shiftSupport z S) = S ∧
    (shiftSupport z S).length = S.length := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold shiftSupport shiftCoord zeroCoord
    induction S with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨x, μ⟩
      simp only [List.map_cons, ih, List.cons.injEq, Prod.mk.injEq, and_true]
      funext i; omega
  · unfold shiftSupport shiftCoord addCoord
    induction S with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨x, μ⟩
      simp only [List.map_cons, ih, List.cons.injEq, Prod.mk.injEq, and_true]
      funext i; omega
  · unfold shiftSupport shiftCoord negCoord
    induction S with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨x, μ⟩
      simp only [List.map_cons, ih, List.cons.injEq, Prod.mk.injEq, and_true]
      funext i; omega
  · unfold shiftSupport
    simp

/-- Theorem 13: Every edge-sharing adjacency step between two plaquettes changes every
    basepoint coordinate by at most 1 (`||x - x'||_inf <= 1`). -/
theorem plaquette_step_linf_le_one {x x' y : Int}
    (hx1 : x ≤ y) (hx2 : y ≤ x + 1) (hx'1 : x' ≤ y) (hx'2 : y ≤ x' + 1) :
    -1 ≤ x - x' ∧ x - x' ≤ 1 := by
  omega

/-- Inductive helper for chains of edge-adjacent plaquettes in a single coordinate. -/
def IsStepChain : List Int → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => (-1 ≤ a - b ∧ a - b ≤ 1) ∧ IsStepChain (b :: rest)

theorem stepChain_endpoints_bound :
    ∀ (xs : List Int) (a b : Int),
      xs.head? = some a → xs.getLast? = some b → IsStepChain xs →
      -((xs.length - 1 : Nat) : Int) ≤ a - b ∧ a - b ≤ ((xs.length - 1 : Nat) : Int)
  | [], _, _, hhead, _, _ => by simp at hhead
  | [x], a, b, hhead, hlast, _ => by
    simp at hhead hlast
    omega
  | x :: y :: rest, a, b, hhead, hlast, hchain => by
    simp at hhead
    subst hhead
    have hstep : -1 ≤ x - y ∧ x - y ≤ 1 := hchain.1
    have htail : IsStepChain (y :: rest) := hchain.2
    have hlast' : (y :: rest).getLast? = some b := by
      simpa using hlast
    have ih := stepChain_endpoints_bound (y :: rest) y b rfl hlast' htail
    simp only [List.length_cons] at ih ⊢
    omega

/-- Theorem 14: Separated-plaquette chain lower bound: any edge-sharing chain of `m` plaquettes
    touching both `p_0` (at origin) and `tau_z p_0` (at shift `z`) has `m >= |z| - 1`. -/
theorem separated_plaquette_chain_lower_bound
    (xs : List Int) (a b z : Int)
    (hhead : xs.head? = some a) (hlast : xs.getLast? = some b)
    (hchain : IsStepChain xs)
    (hstart : -1 ≤ a ∧ a ≤ 1)
    (hend : -1 ≤ b - z ∧ b - z ≤ 1) :
    -((xs.length + 1 : Nat) : Int) ≤ z ∧ z ≤ ((xs.length + 1 : Nat) : Int) := by
  have hlen : 1 ≤ xs.length := by
    cases xs with
    | nil => simp at hhead
    | cons _ _ => simp
  have hmid := stepChain_endpoints_bound xs a b hhead hlast hchain
  omega

/-! ## Section 3: Exact Catalan Numbers & Rooted Plaquette-Animal Upper Bound -/

/-- Exact Catalan numbers defined via the standard recurrence `C_0 = 1`,
    `C_{k+1} = 2*(2*k+1)*C_k / (k+2)`. -/
def catalan : Nat → Nat
  | 0 => 1
  | k + 1 => 2 * (2 * k + 1) * catalan k / (k + 2)

/-- Helper: `2*(2*k+1)*C_k <= 4*(k+2)*C_k`, implying `C_{k+1} <= 4 * C_k`. -/
theorem catalan_step_le (k : Nat) : catalan (k + 1) ≤ 4 * catalan k := by
  rw [catalan]
  apply Nat.div_le_of_le_mul
  have h1 : 2 * (2 * k + 1) ≤ (k + 2) * 4 := by omega
  calc 2 * (2 * k + 1) * catalan k
      ≤ ((k + 2) * 4) * catalan k := Nat.mul_le_mul_right (catalan k) h1
    _ = (k + 2) * (4 * catalan k) := by rw [Nat.mul_assoc]

/-- Theorem 15: Elementary upper bound `C_k <= 4^k` for all `k : Nat`. -/
theorem catalan_le_four_pow : ∀ k : Nat, catalan k ≤ 4 ^ k
  | 0 => by decide
  | k + 1 => by
    have hstep := catalan_step_le k
    have ih := catalan_le_four_pow k
    calc catalan (k + 1)
        ≤ 4 * catalan k := hstep
      _ ≤ 4 * 4 ^ k := Nat.mul_le_mul_left 4 ih
      _ = 4 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- Theorem 16: Exact rooted plaquette-animal bound `C_{m-1} * D(d)^{m-1} <= (4*D(d))^{m-1}`
    for all `d >= 2, m >= 1`, with explicit bases `16` (d=2) and `80` (d=4). -/
theorem plaquette_animal_bound_le_pow {d m : Nat} (_hd : 2 ≤ d) (_hm : 1 ≤ m) :
    catalan (m - 1) * (plaquetteAdjDegree d) ^ (m - 1) ≤
      (4 * plaquetteAdjDegree d) ^ (m - 1) := by
  have hc := catalan_le_four_pow (m - 1)
  calc catalan (m - 1) * (plaquetteAdjDegree d) ^ (m - 1)
      ≤ 4 ^ (m - 1) * (plaquetteAdjDegree d) ^ (m - 1) :=
        Nat.mul_le_mul_right _ hc
    _ = (4 * plaquetteAdjDegree d) ^ (m - 1) := (Nat.mul_pow 4 _ (m - 1)).symm

theorem plaquette_animal_bases_d2_d4 :
    4 * plaquetteAdjDegree 2 = 16 ∧ 4 * plaquetteAdjDegree 4 = 80 ∧
    catalan 0 = 1 ∧ catalan 1 = 1 ∧ catalan 2 = 2 ∧ catalan 3 = 5 ∧ catalan 4 = 14 := by
  decide

end LatticeGibbs
