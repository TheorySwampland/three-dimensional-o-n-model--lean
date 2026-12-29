module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Diamond.Cone
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Sector

/-! The unit-diamond spectrum is standard by the intrinsic past-cone separation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open MeasureTheory Critical QFTInfra.Foundation UniqueCFT.Modular ClosedSubmodule
open Critical.Rotation (EnergyPoint)
open Margin (realWindows realWindows_mono spectralLeg windows_subset_realWindows)
open Projection (windows)
open Projection.Inversion (ordered region)
open scoped InnerProductSpace

theorem region_standard_of_ordered {σ : Measure EnergyPoint} {Δ C : ℝ}
    (hk : ∀ F H : RealTest, HasCompactSupport ⇑F → HasCompactSupport ⇑H →
      Integrable (ordered Δ C F H) ∧
        ⟪spectralLeg σ F, spectralLeg σ H⟫_ℂ = ∫ u, ordered Δ C F H u)
    (hd : ∀ D : Set (Point 2), D.Nonempty → IsOpen D →
      Dense (Submodule.span ℂ (windows (spectralLeg σ) D) : Set (Lp ℂ 2 σ)))
    (hclose : ∀ D : Set (Point 2),
      closure (windows (spectralLeg σ) D) = (realWindows σ D : Set (Lp ℂ 2 σ))) :
    Standard (realWindows σ region) := by
  let K := realWindows σ region
  obtain ⟨S,hS⟩ := past_standard hk hd hclose 1
  have hsub : region ⊆ past 1 := by
    rw [← diamond_unit]
    exact diamond_subset_past 1 1
  have hle : K ≤ S.toClosedSubmodule := by
    rw [hS]
    exact realWindows_mono σ hsub
  have hi : K.mulI ≤ S.toClosedSubmodule.mulI := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_mulI_iff.mp hz
    exact mulI_mem (hle hy)
  have hsep : K ⊓ K.mulI = ⊥ := eq_bot_mono (inf_le_inf hle hi) S.IsSeparating
  have hdense : Dense (Submodule.span ℂ (windows (spectralLeg σ) region) : Set (Lp ℂ 2 σ)) := by
    rw [← diamond_unit]
    exact hd _ (diamond_nonempty (by norm_num)) (diamond_open 1 1)
  exact ⟨⟨K,hsep,Margin.cyclic_of_dense_span K (windows_subset_realWindows σ region) hdense⟩,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
