module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Deficit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Deficit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Deficit
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Marginal
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick.Result

/-! The standard twist bound supplies a common sharp-box deficit on
the critical row. All magnetic clusters inherit strict fourth moments
before any assumption on their dilation orbits. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Critical Critical.Interaction Collision Filter NonGaussian
open NonGaussian.Threshold (free_at_chi betaChi_pos)
open QFTInfra.WightmanAxiom

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

theorem critical_gap_of_twist (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ ε > (0 : ℝ), ∀ R : ℕ, 64 ≤ R → ε ≤ Charge.gap ν R := by
  obtain ⟨_, hg⟩ := Growth.of_twist hν ht
  obtain ⟨c, hc, hl⟩ := hg.anchor
  obtain ⟨ε, hε, h⟩ := Thermal.Length.gap_of_axial ht hc
  rw [StatisticalMechanics.free_unique hν free_at_chi] at hl ⊢
  let b : Thermal.Length.Band := ⟨betaChi, half_le_self betaChi_pos.le, le_rfl⟩
  exact ⟨ε, hε, fun R hR => h b R hR (hl R (by omega))⟩

theorem strict_of_twist (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ht : Current.BoundedTwist) (hQ : Q ∈ clusterLaws ν S p) :
    HasNonGaussianMarginal Q ∧
      ∀ e : SpinSpace 2, ‖e‖ = 1 → ∀ f : Fin 4 → RealTest, IsQuartet f →
        fourthCumulant Q e f < 0 := by
  obtain ⟨a, ha, hl⟩ := hQ
  obtain ⟨ε, hε, h⟩ := critical_gap_of_twist hν ht
  exact strict_of_mesh_gap hν hS hp ha hl hε
    (((meshRadius_tendsto ha).eventually_ge_atTop 64).mono fun _ => h _)

theorem normalized_strict (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ht : Current.BoundedTwist) (hQ : Q ∈ clusterLaws ν S p) :
    IsNondegenerate (normalizedLaw Q) ∧ HasNonGaussianMarginal (normalizedLaw Q) ∧
      ∀ e : SpinSpace 2, ‖e‖ = 1 → ∀ f : Fin 4 → RealTest, IsQuartet f →
        fourthCumulant (normalizedLaw Q) e f < 0 := by
  obtain ⟨_, hg⟩ := Growth.of_twist hν ht
  have hu := inv_pos.mpr (Real.sqrt_pos.mpr (hg.unit hν hS hp hQ))
  have hn := nondegenerate_map_smul (cluster_unit hν hS hp hQ).1 hu
  have hs (e : SpinSpace 2) (he : ‖e‖ = 1) (f : Fin 4 → RealTest) (hf : IsQuartet f) :
      fourthCumulant (normalizedLaw Q) e f < 0 := by
    rw [normalizedLaw, fourthCumulant_map_smul]
    exact mul_neg_of_pos_of_neg (pow_pos hu _) ((strict_of_twist hν hS hp ht hQ).2 e he f hf)
  exact ⟨hn, marginal_of_fourth_ne hn (hs (EuclideanSpace.single (0 : Fin 2) 1)
    ((PiLp.norm_single 2 (β := fun _ : Fin 2 => ℝ) 0 1).trans norm_one) (fun _ => plateau)
    (fun _ => ⟨plateau_ne_zero, plateau_nonneg⟩)).ne, hs⟩

theorem normalized_interacting (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ht : Current.BoundedTwist) (hQ : Q ∈ clusterLaws ν S p)
    (hr : Reconstructs (normalizedLaw Q) M W) :
    HasNonzeroTruncatedFourPoint W ∧ HasNonzeroTwoPoint (N := 2) W :=
  Wick.of_component_negative hr.1 hr.2.2.1 hr.2.2.2.1 fun i =>
    (normalized_strict hν hS hp ht hQ).2.2 (EuclideanSpace.single i 1)
      ((PiLp.norm_single 2 (β := fun _ : Fin 2 => ℝ) i 1).trans norm_one)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
