module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Scale.Sequence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Design
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Annulus.Plan

/-! Supply a public thermal net after its physical pitch is fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction
open Response (mesh mesh_val)
open scoped Topology

open Mesh.Root (Nets)
open Mesh (depth)
open Selection.Observation.Estimate.Discrete.Change.Rigid.More (Estimated)
open Response.Annulus (charge cutoff)

variable {S : LatticeFamily} {Q : FieldLaw 2} {d : Design} {a θ P : ℝ} {m : ℕ}

/-- Fix the public pitch, then take the spin lattice sufficiently fine.
The depth and the exponential rate do not depend on the lattice. -/
theorem Sequence.supply (r : Sequence S Q) (hA : 1 < d.A) (hθ : 0 < θ)
    (hu : Uniform d m a P θ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᶠ i in atTop,
      ∃ N : Nets, N.k = d.k ∧ N.D = d.height ∧ N.length false = r.n i * h ∧
        N.Comparable ∧ Estimated m N false (XY.freeState (r.b i)) d.window (depth d.A h)
          (charge P a (depth d.A h)) := by
  obtain ⟨ℓ₀,M₀,hest⟩ := hu
  filter_upwards [Response.Coarse.positive,Response.Coarse.depth_large d.hA,
    (cutoff (zero_lt_one.trans hA)).eventually_ge_atTop M₀] with h hh hM hM₀
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp r.fine).atTop_mul_const hh
  have hm : Tendsto (fun i => (r.n i : ℝ) * h * Thermal.m (r.b i)) atTop (𝓝 0) := by
    have hm := r.mass.const_mul h
    rw [mul_zero] at hm
    exact hm.congr fun i => by rw [← mul_assoc,mul_comm h]
  filter_upwards [ht.eventually_ge_atTop ℓ₀,ht.eventually_ge_atTop (4 * d.k),
    hm.eventually_le_const hθ] with i hℓ hs hθ'
  let N := Response.Root.design d.k d.height d.A h (r.n i) d.hk hs hM
  refine ⟨N,rfl,rfl,rfl,?_,hest _ _ (Detect.Row.of_band (r.b i)) _ hM₀ N rfl rfl false hℓ hθ'⟩
  intro b c
  change (r.n i : ℝ) * h ≤ 2 * (r.n i * h)
  exact le_mul_of_one_le_left (N.length_pos b).le one_le_two

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work
end
