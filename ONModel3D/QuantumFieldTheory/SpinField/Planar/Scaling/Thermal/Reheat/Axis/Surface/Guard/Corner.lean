module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Corner.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Corner
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Both panels are chosen separately in each finite box. The common
spin window contains their entire supports. Only the final information
between true records is taken to the infinite-volume law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard

open MeasureTheory Filter Finset StatisticalMechanics PhaseDiagram
open NonGaussian (boxSum)
open UniqueCFT.Entropy (cmi)
open Equator.Window
open Equator.Window.Ramp (Panel truth)
open Equator.Window.Bridge (panelUnit)
open Equator.Prior.Sheet (Covered window)
open Equator.Arm.Opening.Guard.Corner (cube_le name_truth name_read)

/-- The finite annulus comparison at a scale within the mass cutoff. -/
def Relay : Prop :=
  ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∃ L d : ℝ, 0 < L ∧ 0 < d ∧ ∀ᶠ r : ℕ in atTop,
    ∀ β : Length.Band, (r:ℝ)*Thermal.m β ≤ 1 →
      ∀ (c : Site) (J : Finset Site) (n : ℕ), Covered k 1 J →
        move c (box (20*r)) ⊆ box n → ∃ Y : Panel,
          Y.Fits (move c (box (2*r)) \ move c (box r)) L ∧
          (∀ x ∈ Y.support, ∀ y ∈ J, d*r ≤ ‖x - y‖) ∧
          ∀ P Q V : Finset Site, P ⊆ move c (box r) → Disjoint Q (move c (box (2*r))) →
            window c r ⊆ V → neighborhood V ⊆ box n → J ⊆ V → Q ⊆ V →
            cmi (Ramp.Shell.H (sample β n) (boxSum (XY.freeState β) r) V)
              (truth P) (truth J ∪ Y.read) (truth Q) ≤ ε

theorem corner_of_relay (htw : Current.BoundedTwist) (h : Relay) : Corner := by
  intro ε hε
  have he : 0 < ε/3 := by positivity
  obtain ⟨L,c,hL,hc,hr⟩ := h 1 (ε/3) he
  obtain ⟨k,hk,hx⟩ := Corner.cross htw hL hc he
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨2*k,1/(k:ℝ),by positivity,?_⟩
  have ht : Tendsto (fun r : ℕ => k*r) atTop atTop :=
    tendsto_id.const_mul_atTop' (show 0 < k by omega)
  filter_upwards [hr,ht.eventually hr,hx] with r h₁ h₂ h₃ β hβ o J P Q hJ hP hQ
  let ν := XY.freeState β
  have hν := Detect.Row.of_band β
  have hk₂ : 2*r ≤ k*r := Nat.mul_le_mul_right r (by omega)
  have hmq : ((k*r:ℕ):ℝ)*Thermal.m β ≤ 1 := by
    rw [Nat.cast_mul,mul_assoc,mul_comm]
    exact (le_div_iff₀ hk').mp hβ
  have hmr : (r:ℝ)*Thermal.m β ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show r ≤ k*r by omega))
      (m_nonneg (Length.in_band β.property))).trans hmq
  let V := J ∪ Q ∪ move o (box (20*(k*r)))
  have hj : J ⊆ V := subset_union_left.trans subset_union_left
  have hq : Q ⊆ V := subset_union_right.trans subset_union_left
  have ho : move o (box (20*(k*r))) ⊆ V := subset_union_right
  have hp : P ⊆ V := hP.trans ((cube_le (by omega)).trans ho)
  refine le_of_tendsto (cmi_limit β J P Q) ?_
  filter_upwards [eventually_subset_box (neighborhood V)] with n hnb
  have hv := (subset_neighborhood V).trans hnb
  obtain ⟨Y,hY,hy,hs⟩ := h₁ β hmr o J n hJ.covered ((cube_le (by omega)).trans (ho.trans hv))
  obtain ⟨Z,hZ,hz,hs'⟩ := h₂ β hmq o J n hJ.covered (ho.trans hv)
  have hbig : Disjoint Q (move o (box (2*(k*r)))) := by rwa [← mul_assoc]
  have hmid : Disjoint Q (move o (box (2*r))) := hbig.mono_right (cube_le (by omega))
  have hYo : Y.support ⊆ move o (box (2*r)) := hY.1.trans sdiff_subset
  have hxr := hν.boxSum_pos r
  have hxq := hν.boxSum_pos (k*r)
  let T := Ramp.Shell.H (sample β n) (boxSum ν (k*r)) V
  have hμ : LayerBridge.Surface.InRegion (β:ℝ) V (sample β n) :=
    Detect.Window.Ramp.Budget.Density.in_region XY.aligned hnb
  have hV := (hμ V (Subset.refl _)).window
  let U := panelUnit Y (boxSum ν r) (boxSum ν (k*r))
  have e₁ : cmi T (truth P) (truth J ∪ U.read) (truth Q) ≤ ε/3 := by
    have hi := Panel.cmi_name hV hxr.ne' hxq.ne' (truth P) (truth J ∪ Y.read) (truth Q)
    rw [image_union,name_truth,name_truth,name_truth,name_read] at hi
    exact hi.trans_le (hs P Q V hP hmid (Equator.Prior.Sheet.window_subset ((cube_le (by omega)).trans ho)) hnb hj hq)
  have e₂ : cmi T (truth Y.support) (truth J ∪ Z.read) (truth Q) ≤ ε/3 :=
    hs' Y.support Q V (hYo.trans (cube_le hk₂)) hbig (Equator.Prior.Sheet.window_subset ho) hnb hj hq
  have e₃ : cmi T U.read (truth J) Z.read ≤ ε/3 :=
    h₃ β ν hν hmq o J Y Z ⟨hYo,hY.2⟩ hZ hy hz hj ((cube_le (by omega)).trans ho) hv
  have hd : Disjoint U.support Z.support := by
    refine disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp (hZ.1 hx')).2 ?_
    exact cube_le hk₂ (hYo hx)
  have hPQ : Disjoint P Q := (hmid.mono_right (hP.trans (cube_le (by omega)))).symm
  have hm : cmi T (truth P) (truth J ∪ U.read ∪ truth Q) (∅ ∪ truth Q) = 0 := by
    refine Detect.Window.Ramp.Shell.private_channels hV _ _ fun i hi => ?_
    rw [empty_union,Ramp.sites_truth] at hi
    exact mem_union_right _ ((Ramp.mem_truth i Q).mpr hi)
  have hn : cmi T (truth Q) (truth J ∪ Z.read ∪ truth Y.support) (∅ ∪ U.read) = 0 := by
    refine Detect.Window.Ramp.Shell.private_channels hV _ _ fun i hi => ?_
    rw [empty_union,Ramp.sites_read] at hi
    exact mem_union_right _ ((Ramp.mem_truth i Y.support).mpr hi)
  have hb := Ramp.two_ends (Detect.Window.Ramp.Shell.submodular hV (boxSum ν (k*r))) (Ramp.truth_disjoint hPQ)
    (Ramp.truth_disjoint (hmid.mono_right hYo)) (disjoint_empty_right _)
    (disjoint_empty_right _) (Ramp.truth_read Q U) (Ramp.read_disjoint hd) hm hn
  rw [union_empty] at hb
  rw [← Panel.exact_cost (boxSum ν (k*r)) hnb hj hp hq]
  linarith only [hb,e₁,e₂,e₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard
end
