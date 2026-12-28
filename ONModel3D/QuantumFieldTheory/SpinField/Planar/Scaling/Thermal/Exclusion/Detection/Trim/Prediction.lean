module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Trim.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Source.Preparation

/-! Uniform control of the local charge cost from two source predictions
at arbitrary lattice radii, including a moving distant source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection

namespace Trim

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Critical.Cut (crossing mem_crossing crossing_disjoint crossing_ends box_subset)
open Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap (punctured)
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open Wall (Observable vacuum)
open Delete.Source (density density_nonneg free far)

variable {t L : ℕ}

open Stress.Fixed (prediction)

/-- The source radii may be chosen separately for every inspected annulus. -/
def Prepared (p : Wall.Pair) (t L : ℕ) (M : ℝ) : Prop :=
  ∃ (u r : ℕ) (x : Site) (Z : Observable),
    2 ≤ u ∧ u ≤ t ∧ DependsOn p.X (box u : Set Site) ∧
    1 ≤ r ∧ 40 * (r : ℝ) ≤ ‖x‖ ∧ 40 * (L : ℝ) ≤ ‖x‖ ∧
    DependsOn Z (box r : Set Site) ∧ (∀ σ, p.Y σ = Z (shift x σ)) ∧
    prediction p.X u * prediction Z r ≤ M

theorem prepare (ht : Current.BoundedTwist) :
    ∃ C > (0 : ℝ), ∀ {t L : ℕ} {p : Wall.Pair} {M : ℝ}, 4*t ≤ L →
      Prepared p t L M → Support p t L ∧ cost p t L ≤ C * M := by
  obtain ⟨I,hi,hin⟩ := Delete.Source.free_le_prediction ht
  obtain ⟨O,ho,hout⟩ := Delete.Source.distant ht
  refine ⟨I * O, mul_pos hi ho, ?_⟩
  intro t L p M hL hp
  obtain ⟨u,r,x,Z,hu,hu',hd,hr,hxr,hx,hZ,he,hm⟩ := hp
  have hv := hin hu (by omega : 4*u ≤ 4*t) p.X p.near_nonneg hd
  have hw : (∫ σ, density (4*L) σ * p.Y σ ∂vacuum) ≤ O * prediction Z r := by
    simp_rw [he]
    exact hout (by omega : 1 ≤ L) hr hxr hx hZ
  refine ⟨⟨by omega, hL, hd.mono (Finset.coe_subset.mpr (box_subset (by omega))), ?_⟩, ?_⟩
  · rw [funext he]
    obtain ⟨_,T,hT,hnear⟩ := Door.near_shift x Z.continuous hZ
    refine hT.mono ?_
    intro y hy
    change 3 * (↑(4*L : ℕ) : ℝ) ≤ 2 * ‖y‖
    push_cast
    linarith only [hnear y hy,hx,hxr,norm_sub_norm_le x y,norm_sub_rev x y,norm_nonneg x]
  · have hv₀ : 0 ≤ ∫ σ, p.X σ ∂free (4*t) := integral_nonneg p.near_nonneg
    have hw₀ : 0 ≤ ∫ σ, density (4*L) σ * p.Y σ ∂vacuum :=
      integral_nonneg fun σ => mul_nonneg (density_nonneg _ σ) (p.far_nonneg σ)
    refine (mul_le_mul hv hw hw₀ (hv₀.trans hv)).trans ?_
    rw [mul_mul_mul_comm]
    exact mul_le_mul_of_nonneg_left hm (mul_pos hi ho).le

end Trim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection
end
