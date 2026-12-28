module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Domination

/-! Cyclicity in the exterior variable is equivalent to uniform
absolute continuity of the squared norms for bounded trial vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Domination

variable {ι : Type*} {l : Filter ι} {Ω E : ι → Type*}
  [∀ i, MeasurableSpace (Ω i)] [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] {μ : ∀ i, Measure (Ω i)}
  {w v : ∀ i, Lp (E i) 2 (μ i)}

/-- The same constant works for all exterior events at each
sufficiently fine lattice spacing. -/
def Controls (l : Filter ι) (w v : ∀ i, Lp (E i) 2 (μ i)) : Prop :=
  ∀ ε > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ᶠ i in l,
    ∀ s : Set (Ω i), MeasurableSet s → mass (v i) s ≤ ε + C * mass (w i) s

theorem equivalent : Controls l w v ↔ Collar.Cyclic l w v := by
  constructor
  · intro h ε hε
    obtain ⟨C,hC,h⟩ := h (ε/2) (half_pos hε)
    refine ⟨Real.sqrt (2*C),?_⟩
    filter_upwards [h] with i hi
    have he := truncate (v i) (w i) hC hi
    rwa [show 2 * (ε/2) = ε from by ring] at he
  intro h ε hε
  obtain ⟨C,h⟩ := h (ε/2) (half_pos hε)
  refine ⟨2*C^2,by positivity,?_⟩
  filter_upwards [h] with i hi
  obtain ⟨u,hu,hu'⟩ := hi
  intro s _
  exact (estimate (v i) u (w i) hu' s).trans (by linarith only [hu])

def Uniform (l : Filter ι) (w v : ∀ i, Lp (E i) 2 (μ i)) : Prop :=
  ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ i in l,
    ∀ s : Set (Ω i), MeasurableSet s → mass (w i) s ≤ δ → mass (v i) s ≤ ε

theorem of_uniform {B : ℝ} (hv : ∀ᶠ i in l, ‖v i‖ ≤ B) (hu : Uniform l w v) :
    Controls l w v := by
  intro ε hε
  obtain ⟨δ,hδ,he⟩ := hu ε hε
  refine ⟨B^2/δ,by positivity,?_⟩
  filter_upwards [he,hv] with i hi hb
  intro s hs
  rcases le_total (mass (w i) s) δ with h | h
  · exact (hi s hs h).trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (nonneg _ _)))
  refine (bound _ _).trans ((pow_le_pow_left₀ (norm_nonneg _) hb 2).trans ?_)
  exact (le_of_eq (div_mul_cancel₀ (B^2) hδ.ne').symm).trans
    ((mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ B^2/δ)).trans
      (le_add_of_nonneg_left hε.le))

omit [∀ i, InnerProductSpace ℝ (E i)] in
theorem Controls.uniform (h : Controls l w v) : Uniform l w v := by
  intro ε hε
  obtain ⟨C,hC,he⟩ := h (ε/2) (half_pos hε)
  refine ⟨ε/2/(C+1),by positivity,?_⟩
  filter_upwards [he] with i hi
  intro s hs hw
  have he' := (le_div_iff₀ (by positivity : 0 < C+1)).mp hw
  linarith only [hi s hs,he',nonneg (w i) s]

end Domination

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
