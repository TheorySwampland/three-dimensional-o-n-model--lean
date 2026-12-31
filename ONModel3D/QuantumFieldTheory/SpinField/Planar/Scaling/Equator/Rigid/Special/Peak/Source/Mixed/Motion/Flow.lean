module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Motion.Ward
public import UniqueCFT.Conformal.InversionGeometry

/-! Integrate the special conformal flow in the third direction. Each insertion has its own scalar weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Set
open QFTInfra.Foundation (Point Config)
open Mixed (Symbol Table)
open Stress.Fixed (Observable)
open Critical NonGaussian
open UniqueCFT (sqLength specialMap specialDenom)
open scoped Topology

variable {m : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {u : Ultrafilter ℕ} {X : ℕ → Observable}
    (A : Table u ν t X) (v : Fin m → Symbol) (d : ℝ)


theorem along_pole (hK : SpecialWard A v d) {z : Config 2 m} (hz : Function.Injective z)
    (hp : ∀ i (s : ℝ), 0 < specialDenom (s • pole) (z i)) :
    A.H m v z = (∏ i, specialDenom pole (z i) ^ (-dimension d (v i))) *
      A.H m v (specialMap pole ∘ z) := by
  let y := fun s : ℝ => specialMap (s • pole) ∘ z
  let F := fun s => A.H m v (y s)
  let W := fun s : ℝ => ∏ i, specialDenom (s • pole) (z i) ^ (-dimension d (v i))
  let b := fun s => ∑ i, dimension d (v i) * (2*y s i 2)
  have hi (s) : Function.Injective (y s) :=
    fun i j he => hz (UniqueCFT.specialMap_injective (hp i s) (hp j s) he)
  have hF (s) : HasDerivAt F (fderiv ℝ (A.H m v) (y s) (Thermal.Exclusion.Delete.Exterior.Shell.velocity 1 ∘ y s)) s := by
    have hy : HasDerivAt y (Thermal.Exclusion.Delete.Exterior.Shell.velocity 1 ∘ y s) s := by
      rw [← pole_velocity]
      exact hasDerivAt_pi.mpr fun i => UniqueCFT.hasDerivAt_specialMap (hp i s)
    exact ((A.read v).analytic (hi s)).differentiableAt.hasFDerivAt.comp_hasDerivAt s hy
  have hW (s) : HasDerivAt W (b s * W s) s := by
    refine UniqueCFT.hasDerivAt_prod_of_relative Finset.univ
      (fun i s => specialDenom (s • pole) (z i) ^ (-dimension d (v i)))
      (fun i => dimension d (v i) * (2*y s i 2)) s ?_
    intro i _
    refine (UniqueCFT.hasDerivAt_specialWeight (dimension d (v i)) (hp i s)).congr_deriv ?_
    rw [pole_dot]
    simp only [y,Function.comp_apply]
    ring
  have hc := weighted_constant (b := b) hF hW (fun s => hK (hi s)) 1
  have he (w : Point 2) : specialDenom 0 w = 1 := by simp [specialDenom,sqLength]
  have hy : y 0 = z := by
    funext i
    simp only [y,Function.comp_apply,zero_smul,specialMap,he,inv_one,smul_zero,sub_zero,one_smul]
  have hy' : y 1 = specialMap pole ∘ z := by unfold y; rw [one_smul]
  simpa only [F,W,hy,hy',zero_smul,he,Real.one_rpow,Finset.prod_const_one,one_mul,
    one_smul] using hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
