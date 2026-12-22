module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave.Block
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget.Segment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Mixed wave schedule of `growth/height.md`. A dyadic index is read
only by a segment containing it. In particular a gap, including an initial
one, contributes neither a change of coordinates nor a random coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave

open Budget

def amplitude (δ : ℝ) (k₀ k : ℕ) (s : Segment) : ℝ :=
  if s.long then δ / k else 1 / (k₀ : ℝ)^2

def layers (k : ℕ) (s : Segment) : ℕ := if s.long then k else 1

def change (ω : ℕ → Coeff) (δ : ℝ) (k₀ k : ℕ) (s : Segment) : Space → Space :=
  block ω (amplitude δ k₀ k s) s.v (layers k s)

/-- The transformations from earlier, coarser segments act on the outside. -/
def compose (ω : ℕ → Coeff) (δ : ℝ) (k₀ k : ℕ) : List Segment → Space → Space
  | [], x => x
  | s :: L, x => change ω δ k₀ k s (compose ω δ k₀ k L x)

/-- Evaluate on the full list for the final height, or on its prefix
for the height at a given arrival. -/
def height (ω : ℕ → Coeff) (δ : ℝ) (k₀ k : ℕ) (L : List Segment) (x : Space) : ℝ :=
  compose ω δ k₀ k L x 0

def U (δ : ℝ) (k₀ : ℕ) (L : List Segment) : ℝ :=
  Real.exp (12 * δ * longCount L + 12 / (k₀ : ℝ)^2 * shortCount L)

theorem U_pos (δ : ℝ) (k₀ : ℕ) (L : List Segment) : 0 < U δ k₀ L := Real.exp_pos _

variable {δ η : ℝ} {k₀ k J N : ℕ} {X : ℕ → ℝ} {s : Segment} {L : List Segment}

theorem amplitude_nonneg (hδ : 0 ≤ δ) (k₀ k : ℕ) (s : Segment) :
    0 ≤ amplitude δ k₀ k s := by
  unfold amplitude
  split <;> positivity

theorem amplitude_mul_layers (δ : ℝ) (k₀ : ℕ) (hk : 0 < k) (s : Segment) :
    amplitude δ k₀ k s * layers k s = if s.long then δ else 1 / (k₀ : ℝ)^2 := by
  cases h : s.long <;> simp [amplitude, layers, h, Nat.ne_of_gt hk]

theorem valid_layers_le (hs : s.Valid X η k₀ k) (hk₀ : 0 < k₀) :
    s.u + layers k s ≤ s.v := by
  unfold Segment.Valid at hs
  unfold layers
  split <;> simp_all
  omega

variable (ω : ℕ → Coeff) (δ : ℝ) (k₀ k : ℕ)

@[simp] theorem compose_nil (x : Space) : compose ω δ k₀ k [] x = x := rfl

theorem compose_cons (s : Segment) (L : List Segment) (x : Space) :
    compose ω δ k₀ k (s :: L) x = change ω δ k₀ k s (compose ω δ k₀ k L x) := rfl

theorem compose_append (L M : List Segment) (x : Space) :
    compose ω δ k₀ k (L ++ M) x = compose ω δ k₀ k L (compose ω δ k₀ k M x) := by
  induction L with
  | nil => rfl
  | cons s L ih => rw [List.cons_append, compose_cons, compose_cons, ih]

theorem height_append (L M : List Segment) (x : Space) :
    height ω δ k₀ k (L ++ M) x = height ω δ k₀ k L (compose ω δ k₀ k M x) := by
  rw [height, height, compose_append]

theorem continuous_compose (L : List Segment) :
    Continuous fun p : (ℕ → Coeff) × Space => compose p.1 δ k₀ k L p.2 := by
  induction L with
  | nil => exact continuous_snd
  | cons s L ih =>
    exact (continuous_block (amplitude δ k₀ k s) s.v (layers k s)).comp
      (continuous_fst.prodMk ih)

theorem continuous_height (L : List Segment) :
    Continuous fun p : (ℕ → Coeff) × Space => height p.1 δ k₀ k L p.2 :=
  (EuclideanSpace.proj 0).continuous.comp (continuous_compose δ k₀ k L)

theorem continuous_height_at (L : List Segment) (x : Space) :
    Continuous fun ω => height ω δ k₀ k L x :=
  (continuous_height δ k₀ k L).comp (continuous_id.prodMk continuous_const)

variable {ω δ k₀ k} {ω' : ℕ → Coeff}

theorem block_congr {u v n : ℕ} (h : u + n ≤ v)
    (he : ∀ j, u < j → j ≤ v → ω j = ω' j) (θ : ℝ) (x : Space) :
    block ω θ v n x = block ω' θ v n x := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [block_succ, block_succ, he v (by omega) le_rfl, ih (v := v - 1) (by omega)]
    exact fun j hj hj' => he j hj (by omega)

/-- Reading a coefficient table only on the selected intervals suffices. -/
theorem compose_congr (hL : Admissible X η k₀ k J N L) (hk₀ : 0 < k₀)
    (he : ∀ s ∈ L, ∀ j, s.u < j → j ≤ s.v → ω j = ω' j) (δ : ℝ) (x : Space) :
    compose ω δ k₀ k L x = compose ω' δ k₀ k L x := by
  induction L generalizing N with
  | nil => rfl
  | cons s L ih =>
    rw [compose_cons, compose_cons, ih hL.tail (fun t ht => he t (.tail _ ht))]
    exact block_congr (valid_layers_le (hL.valid s List.mem_cons_self) hk₀) (he s List.mem_cons_self) _ _

theorem height_congr (hL : Admissible X η k₀ k J N L) (hk₀ : 0 < k₀)
    (he : ∀ s ∈ L, ∀ j, s.u < j → j ≤ s.v → ω j = ω' j) (δ : ℝ) :
    height ω δ k₀ k L = height ω' δ k₀ k L := by
  funext x
  rw [height, height, compose_congr hL hk₀ he]

/-- A replacement anywhere in the next segment does not change the
previous height, even as a function of the spatial variable. -/
theorem height_update {M : List Segment} (hL : Admissible X η k₀ k J N (L ++ s :: M))
    (hk₀ : 0 < k₀) (ω : ℕ → Coeff) {j : ℕ} (hj : j ≤ s.v) (c : Coeff) (δ : ℝ) :
    height (Function.update ω j c) δ k₀ k L = height ω δ k₀ k L := by
  refine height_congr (hL.sublist (List.sublist_append_left _ _)) hk₀ ?_ _
  intro t ht i hi _
  have ho := (List.pairwise_append.mp hL.ordered).2.2 t ht s List.mem_cons_self
  exact Function.update_of_ne (show i ≠ j by have := ho.1; omega) _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave
end
