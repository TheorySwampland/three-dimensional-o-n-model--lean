module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Sheet.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Window

/-! Recover the two stationary comparisons of the meeting argument
from the local responses in a window of square-root distances. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Sheet

open Filter
open scoped Topology

variable {ι E : Type*} [NormedAddCommGroup E]

/-- The distance d is used to start a local window. The larger moment v
only occurs on the output side of the local recovery estimate. -/
structure Response (l : Filter ι) (γ : ℝ) (a e : ι → ℝ)
    (d v : ι → ℤ → ℝ) (y : ι → ℤ → E) : Prop where
  discount : 0 < γ
  small : Tendsto e l (𝓝 0)
  window : ∀ᶠ i in l, Window (d i) γ (a i) (e i)
  detector : ∃ B ≥ (0:ℝ), ∀ᶠ i in l, ∀ j, offset γ j ≤ span (a i) → ‖y i j‖ ≤ B * d i j
  recover : ∃ A > (0:ℝ), ∀ᶠ i in l, ∀ j H, Admissible (d i) γ (a i) (e i) j H →
    max (d i j) (v i j) ≤ A * (‖y i j‖ + H ^ 2)
  shift : ∀ (N : ℕ) (ε : ℝ), 0 < ε → ∃ C > (0:ℝ), ∀ᶠ i in l, ∀ j H,
    Admissible (d i) γ (a i) (e i) j H →
    ∀ t : ℤ, t.natAbs ≤ N → ‖y i (j+t) - y i j‖ ≤ ε * ‖y i j‖ + C * H ^ 2

namespace Response

variable {l : Filter ι} {γ : ℝ} {a e : ι → ℝ} {d v : ι → ℤ → ℝ} {y : ι → ℤ → E}
  (h : Response l γ a e d v y)
include h

theorem comparison : Comparison l γ a e d y := by
  refine ⟨h.discount, h.small, h.window, h.detector, ?_, ?_⟩
  · obtain ⟨A, hA, hr⟩ := h.recover
    exact ⟨A, hA.le, hr.mono fun i hi j H hj => (le_max_left _ _).trans (hi j H hj)⟩
  intro N
  obtain ⟨C, hC, hs⟩ := h.shift N _ (half_pos zero_lt_one)
  refine ⟨C, hC.le, hs.mono fun i hi j H hj t ht => ?_⟩
  simpa only [div_mul_eq_mul_div, one_mul] using hi j H hj t ht

theorem distance :
    ∃ K > (0:ℝ), ∀ᶠ i in l, v i 0 ≤ K * (‖y i 0‖ + a i) := by
  apply h.comparison.distance
  obtain ⟨A, hA, hr⟩ := h.recover
  exact ⟨A, hA, hr.mono fun i hi H hj => (le_max_right _ _).trans (hi 0 H hj)⟩

theorem displacement :
    ∀ ε > (0:ℝ), ∃ K > (0:ℝ), ∀ᶠ i in l,
      ‖y i 1 - y i 0‖ ≤ ε * ‖y i 0‖ + K * a i := by
  apply h.comparison.relative
  intro ε hε
  obtain ⟨C, hC, hs⟩ := h.shift 1 ε hε
  exact ⟨C, hC, hs.mono fun i hi H hj => by simpa only [zero_add] using hi 0 H hj 1 le_rfl⟩

end Response

/-- Recenter the input to the comparison at any point of a visit. -/
abbrev Point (r : ι → ℝ) := Σ i, {j : ℤ // (j.natAbs : ℝ) ≤ r i}

def readAt {r : ι → ℝ} {F : Type*} (x : ι → ℤ → F) (p : Point r) (j : ℤ) :=
  x p.1 (p.2.val + j)

def floorAt {r : ι → ℝ} (u : ι → ℤ → ℝ) (M : ℕ) (p : Point r) : ℝ :=
  u p.1 p.2.val ^ (2*M)

theorem local_of_response {l : Filter ι} {γ : ℝ} {r : ι → ℝ}
    {u d v : ι → ℤ → ℝ} {y : ι → ℤ → E} {M : ℕ} {e : Point r → ℝ}
    (h : Response (comap (fun p : Point r => p.1) l) γ (floorAt u M) e
      (readAt d) (readAt v) (readAt y)) :
    Meet.Local l r y u v M := by
  constructor
  · intro ε hε
    obtain ⟨K, hK, hs⟩ := h.displacement ε hε
    refine ⟨K, hK, ?_⟩
    filter_upwards [eventually_comap.mp hs] with i hi j hj
    simpa only [readAt, floorAt, add_zero] using hi ⟨i, j, hj⟩ rfl
  obtain ⟨K, hK, hs⟩ := h.distance
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_comap.mp hs] with i hi j hj
  simpa only [readAt, floorAt, add_zero] using hi ⟨i, j, hj⟩ rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Sheet
end
