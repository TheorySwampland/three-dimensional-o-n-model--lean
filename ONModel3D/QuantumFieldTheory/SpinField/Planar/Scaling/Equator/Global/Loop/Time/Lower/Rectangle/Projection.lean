module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.SampleShell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Square.Space
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The projected reports can also be read on the strictly enlarged
finite lattice patch, using the original angle and cell phase. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle

open Set Finset Metric StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Prior.Square (below below_place position_le)
open Plane (place)
open Recovery.Block
open Recovery.Block.Screen (region)

theorem sampled_support {F X : Set ℂ} (hF : Sweep.Window F) (hX : Sweep.Window X)
    (ho : IsOpen X) (hFX : closure F ⊆ X) :
    ∃ J₀ : ℕ, 1024 ≤ J₀ ∧ ∀ J : ℕ, J₀ ≤ J → ∀ (N : ℝ), 0 < N →
      ∀ ω : Circle × ℂ,
      (region ((sites ω (magnify N F)).image place) (800*⌊N/(J:ℝ)⌋₊)).image below ⊆
        sites ω (magnify N X) := by
  obtain ⟨δ,hδ,hct⟩ := hF.bounded.isCompact_closure.exists_cthickening_subset_open ho hFX
  obtain ⟨M,hM⟩ := exists_nat_ge (1600/δ)
  refine ⟨max 1024 M,le_max_left _ _,fun J hJ N hN ω u hu => ?_⟩
  have hJ' : (0:ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  let r := ⌊N/(J:ℝ)⌋₊
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨_,hc,hxj⟩ := mem_biUnion.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hc
  have hdist : ‖x - place j‖ ≤ ((800*r : ℕ):ℝ) := by
    apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg (800*r))).mpr
    intro b
    have h := Cover.mem_cube.mp hxj b
    have he : -((800*r : ℕ):ℤ) ≤ x b - place j b ∧ x b - place j b ≤ (800*r : ℕ) :=
      ⟨by omega, by omega⟩
    rw [Pi.sub_apply,Int.norm_eq_abs]
    exact_mod_cast abs_le.mpr he
  have hf : ‖position ω (below x) - position ω j‖ ≤ 1600*(r:ℝ) := by
    have he := position_le ω x (place j)
    rw [below_place] at he
    have hh := mul_le_mul_of_nonneg_left hdist (by norm_num : (0:ℝ) ≤ 2)
    push_cast at hh
    linarith only [he,hh]
  obtain ⟨z,hz,hz'⟩ := (mem_sites (hF.magnify hN).bounded).mp hj
  let w := N⁻¹ • position ω (below x)
  have hw : N • w = position ω (below x) := smul_inv_smul₀ hN.ne' _
  apply (mem_sites (hX.magnify hN).bounded).mpr
  refine ⟨w,hct (mem_cthickening_of_dist_le w z δ _ (subset_closure hz) ?_),hw⟩
  have hz₀ : z = N⁻¹ • position ω j := by rw [← hz',inv_smul_smul₀ hN.ne']
  rw [hz₀,dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hN.le)]
  have hk : (M:ℝ) ≤ J := by exact_mod_cast (le_max_right 1024 M).trans hJ
  have hδJ : 1600 / (J:ℝ) ≤ δ :=
    (div_le_iff₀ hJ').mpr (((div_le_iff₀' hδ).mp hM).trans (mul_le_mul_of_nonneg_left hk hδ.le))
  have hr : (r:ℝ) ≤ N/(J:ℝ) := Nat.floor_le (div_nonneg hN.le hJ'.le)
  refine (mul_le_mul_of_nonneg_left hf (inv_nonneg.mpr hN.le)).trans ?_
  have he : N⁻¹ * (1600 * (N/(J:ℝ))) = 1600/(J:ℝ) := by
    calc
      _ = (1600*(N⁻¹*N))/(J:ℝ) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hN.ne',mul_one]
  exact ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (by norm_num))
    (inv_nonneg.mpr hN.le)).trans_eq he).trans hδJ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle
end
