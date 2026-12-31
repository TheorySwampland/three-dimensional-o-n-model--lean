module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Mesh.Density
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity

/-! A bounded sequence converging against all integrable tests
vanishes in the quadratic form of every integrable kernel. The
dominating marginal includes the full neighborhood of the diagonal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Mesh

open Finset MeasureTheory Critical Filter
open QFTInfra.Foundation (Point)
open scoped Classical Topology

theorem slice {v : ℕ → Point 2 → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hm : ∀ n, Measurable (v n)) (hv : ∀ n x, |v n x| ≤ B)
    (h : ∀ g : Point 2 → ℝ, Integrable g →
      Tendsto (fun n => ∫ y, g y * v n y) atTop (𝓝 0))
    {D : Point 2 × Point 2 → ℝ} (hD : Integrable D) :
    Tendsto (fun n => ∫ z, D z * v n z.2 * v n z.1) atTop (𝓝 0) := by
  let F (n : ℕ) (z : Point 2 × Point 2) := D z * v n z.2 * v n z.1
  have hb (n x) : ‖v n x‖ ≤ B := (Real.norm_eq_abs _).le.trans (hv _ _)
  rw [Measure.volume_eq_prod] at hD
  have hi (n) : Integrable (F n) (volume.prod volume) :=
    (hD.mul_bdd ((hm n).comp measurable_snd).aestronglyMeasurable
      (.of_forall fun z => hb n z.2)).mul_bdd
      ((hm n).comp measurable_fst).aestronglyMeasurable (.of_forall fun z => hb n z.1)
  let G (n : ℕ) (x : Point 2) := ∫ y, F n (x,y)
  have he (n) : (∫ z, D z * v n z.2 * v n z.1) = ∫ x, G n x := by
    rw [Measure.volume_eq_prod]
    exact integral_prod _ (hi n)
  simp_rw [he]
  have ht (x : Point 2) (hx : Integrable (fun y => D (x,y))) :
      Tendsto (fun n => G n x) atTop (𝓝 0) := by
    have hu := (h _ hx).norm.mul_const B
    rw [norm_zero,zero_mul] at hu
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => ?_) hu)
    rw [sub_zero]
    simp only [G,F,integral_mul_const,norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _ _) (norm_nonneg _)
  have ha : (∫ _x : Point 2, (0:ℝ)) = 0 := by simp
  rw [← ha]
  refine tendsto_integral_of_dominated_convergence
    (fun x => ((∫ y, ‖D (x,y)‖) * B)*B)
    (fun n => (hi n).integral_prod_left.aestronglyMeasurable)
    (((hD.norm.integral_prod_left).mul_const B).mul_const B) ?_ ?_
  · intro n
    filter_upwards [hD.prod_right_ae] with x hx
    unfold G
    rw [← integral_mul_const,← integral_mul_const]
    refine (norm_integral_le_integral_norm _).trans (integral_mono ?_
      ((hx.norm.mul_const _).mul_const _) (fun y => ?_))
    · exact ((hx.mul_bdd (hm n).aestronglyMeasurable (.of_forall (hb n))).mul_const (v n x)).norm
    simp only [F,norm_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hb n y) (norm_nonneg _))
      (hb n x) (norm_nonneg _) (mul_nonneg (norm_nonneg _) hB)
  exact hD.prod_right_ae.mono ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Mesh
end
