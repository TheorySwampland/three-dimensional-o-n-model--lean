module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Recover.Result

/-! Read the discrete survival of a long parent entrance as the survival of a single arrival state. The direction is the normalized old gradient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State

open Budget MeasureTheory Filter
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height
open Height.Wave hiding Table
open Height.Experiment
open Bridge Threshold
open Bridge.Prediction (observedSites mem_observedSites)
open scoped ENNReal Topology InnerProductSpace Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Λ : Finset Site} {p : Long.Layer}
  {q r : ↥Λ → ℝ} {a b : ↥Λ} {V c : ℝ} {j ℓ t : ℕ} {ω : Table}

def arrive (p : Long.Layer) (q : ↥Λ → ℝ) (a : ↥Λ) : Arrival := ⟨Λ,p.anchor,a,q⟩

theorem shell_eq (hp : p.Valid) (q : ↥Λ → ℝ) (a : ↥Λ) (c : ℝ) (t : ℕ) (ω : Table) (b : ↥Λ) :
    p.shell Λ c t ω b.val = (arrive p q a).wedge p.s.v c t
      (Normal.direction (p.gradient ω)).val b := by
  ext y
  exact ⟨fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (Layer.cone.direction hp).mp (Layer.in_shell.mp h)⟩,
    fun h => Layer.in_shell.mpr ((Layer.cone.direction hp).mpr (Finset.mem_filter.mp h).2)⟩

theorem exposure_eq (hp : p.Valid) (q : ↥Λ → ℝ) (a : ↥Λ) (hℓ : ℓ ≤ j) (V c : ℝ)
    (ω : Table) (b : ↥Λ) (r : ↥Λ → ℝ) :
    p.exposure ν V c j ℓ ω b r = (arrive p q a).toll ν p.s.v V c (j-ℓ)
      (Normal.direction (p.gradient ω)).val b r := by
  change (∑ i ∈ Finset.Ico ℓ (j+1), _) = ∑ t ∈ Finset.range (j-ℓ+1), V * Marked.unitTime
    ((arrive p q a).wedge p.s.v c t (Normal.direction (p.gradient ω)).val b) (Layer.unit ν p.s.v t) r
  refine Finset.sum_nbij' (fun i => j-i) (fun t => j-t) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_Ico] at hi
    exact Finset.mem_range.mpr (by omega)
  · intro t ht
    rw [Finset.mem_range] at ht
    exact Finset.mem_Ico.mpr (by omega)
  · intro i hi
    rw [Finset.mem_Ico] at hi
    omega
  · intro t ht
    rw [Finset.mem_range] at ht
    omega
  intro i _
  rw [shell_eq hp q a]
  rfl

theorem ends_mem (hb : b ∈ p.localEnds Λ) (q : ↥Λ → ℝ) (a : ↥Λ) :
    b ∈ (arrive p q a).ends p.s.v := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,(le_flat _).trans ?_⟩
  rw [show (4:ℝ) = 2*2 by norm_num]
  refine mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg zero_le_two).mpr fun i => ?_) zero_le_two
  have h₁ := (Finset.mem_filter.mp hb).2 i
  have h₂ := inside_cell p.s.v p.anchor i
  change ‖place p.s.v p.anchor b.val i‖ ≤ 2
  have hp : (0:ℝ) < 2^p.s.v := by positivity
  rw [Arrival.place_flat,norm_div,Real.norm_of_nonneg hp.le,div_le_iff₀ hp,Real.norm_eq_abs]
  have he : (((b.val-p.anchor) i : ℤ):ℝ) = (point b.val i - p.origin i) - (point p.anchor i - p.origin i) := by
    simp only [Pi.sub_apply,Int.cast_sub,point]
    ring
  rw [he]
  refine (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  rw [Layer.size_zero]
  ring

theorem survival_le (hp : p.Valid) (hℓ : ℓ ≤ j) (V c : ℝ) (q : ↥Λ → ℝ) (a : ↥Λ) (ω : Table) :
    p.survival ν V c j ℓ q a ω ≤ (arrive p q a).survive ν p.s.v V c (j-ℓ)
      (Normal.direction (p.gradient ω)).val := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => ends_mem hb q a)
    fun _ _ _ => zero_le).trans' (Finset.sum_le_sum fun b _ => le_of_eq ?_)
  refine congrArg (Marked.total _ q a b) (funext fun r => ?_)
  rw [Layer.damping,exposure_eq hp q a hℓ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State
end
