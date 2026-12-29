module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Outward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Definition
import Mathlib.Tactic.Positivity

/-! The known buffered planar angles serve as the common record for
the two screens. The remaining finite probe can lie arbitrarily far away. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle

open Filter Finset StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Opening.Guard (Flat)
open NonGaussian (betaChi boxSum)
open Plane (place)
open Prior.Square (below place_height)
open Window.Ramp (Panel truth truth_disjoint)
open Recovery.Block
open Recovery.Block.Screen (region)
open Recovery.Relay.Screen (free)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)

theorem buffered_reports {ν : Window.Ramp.Channel.State} (hν : IsFreeBoundaryState betaChi ν)
    {F X : Set ℂ} (hF : Sweep.Window F) (hX : Sweep.Window X) (ho : IsOpen X)
    (hFX : closure F ⊆ X) {ε : ℝ} (hε : 0 < ε) :
    ∃ J₀ : ℕ, 1024 ≤ J₀ ∧ ∀ J : ℕ, J₀ ≤ J →
      ∃ (C : ℕ) (H : ℝ), 1 ≤ C ∧ 0 < H ∧ ∀ᶠ N : ℝ in atTop,
        ∀ ω : Circle × ℂ, ω.2 ∈ cell →
        ∀ (e : Site × Site) (S D : Finset Sweep.Site),
        sites ω (magnify N X) ⊆ S → S.image place ⊆ rect e →
        (∀ x ∈ rect e, place (below x) = x) →
        let r := ⌊N/(J:ℝ)⌋₊
        let A := (sites ω (magnify N F)).image place
        let B := (D \ S).image place
        let Z := S.image place \ A
        let V := region A (800*r)
        let E := (Window.Ramp.White.table hν (boxSum ν r)).H
        1 ≤ r ∧ V.image below ⊆ S ∧ V ⊆ move 0 (box (C*r)) ∧ Disjoint B V ∧ Flat (B ∪ Z) ∧
        ∃ Y W : Panel, Y.Fits V H ∧ W.Fits V H ∧ Disjoint Y.support W.support ∧
          cmi E (truth B) (truth Z ∪ Y.read) (truth A) ≤ ε ∧
          cmi E (truth B) (truth Z ∪ W.read) (truth Y.support) ≤ ε := by
  obtain ⟨J₀,hJ₀,hs⟩ := sampled_support hF hX ho hFX
  refine ⟨J₀,hJ₀,fun J hJ => ?_⟩
  have hJ' : 0 < J := by omega
  have hJ'' : 0 < (J:ℝ) := Nat.cast_pos.mpr hJ'
  obtain ⟨C,hC,hbox⟩ := fixed_screen_box hF hJ'
  obtain ⟨H,hH,hrep⟩ := free hν (Cover.count C 400) ε hε
  have hdiv : Tendsto (fun N : ℝ => N/(J:ℝ)) atTop atTop := by
    simpa only [div_eq_inv_mul,id_eq] using (tendsto_id.const_mul_atTop (inv_pos.mpr hJ''))
  have hf : Tendsto (fun N : ℝ => ⌊N/(J:ℝ)⌋₊) atTop atTop := tendsto_nat_floor_atTop.comp hdiv
  refine ⟨C,H,hC,hH,?_⟩
  filter_upwards [hf.eventually hrep,hf.eventually_ge_atTop 1,eventually_ge_atTop (J:ℝ)]
    with N hscreen hr hN
  intro ω hω e S D hXS hSe hp r A B Z V E
  have hV : V.image below ⊆ S := (hs J hJ N (hJ''.trans_le hN) ω).trans hXS
  have hroom : V ⊆ move 0 (box (C*r)) := hbox N hN ω hω (Set.Subset.rfl)
  obtain ⟨hB,hbase⟩ := plane_base (A := sites ω (magnify N F)) (B := D \ S) e hV hSe hp
    disjoint_sdiff_self_right
  have hflat : Flat (B ∪ Z) := by
    intro x hx
    have h' : ∃ z : Sweep.Site, place z = x := by
      rcases mem_union.mp hx with hx | hx
      · obtain ⟨z,_,hz⟩ := mem_image.mp hx
        exact ⟨z,hz⟩
      · obtain ⟨z,_,hz⟩ := mem_image.mp (mem_sdiff.mp hx).1
        exact ⟨z,hz⟩
    obtain ⟨z,rfl⟩ := h'
    exact place_height z
  refine ⟨hr,hV,hroom,hB.symm,hflat,?_⟩
  have hA : A ⊆ move 0 (box (C*(400*r))) := by
    intro a ha
    have hav := hroom (subset_region A (800*r) ha)
    have hzero : a ∈ move a (box 0) := Cover.mem_cube.mpr fun _ => by simp
    exact Cover.add hav hzero (by
      simpa only [Nat.add_zero] using Nat.mul_le_mul_left C (show r ≤ 400*r by omega))
  obtain ⟨T,U,hT,hU,hTs,hUs,hd,hTv,hUv,hTr,hUr⟩ :=
    outward_shells (k := 100*r) (K := 400*r) (L := 400) e hA hr le_rfl
      (by omega) le_rfl le_rfl (by simpa only [show 2*(400*r)=800*r by omega] using hB)
  rw [show 2*(400*r)=800*r by omega] at hTv hUv
  obtain ⟨Y,hY,hYc⟩ := hscreen T hT Z (rectangular_of_agree hTv hbase hTr)
  obtain ⟨W,hW,hWc⟩ := hscreen U hU Z (rectangular_of_agree hUv hbase hUr)
  have hTB : Disjoint (region T (2*r)) B := hB.mono_left hTv
  have hsmall : cmi E (truth B) (truth Z ∪ W.read) (truth Y.support) ≤ ε := by
    apply le_trans _ (hWc _ _ _ hUs)
    rw [UniqueCFT.Entropy.cmi_symm E (truth B), UniqueCFT.Entropy.cmi_symm E (truth B)]
    exact (Window.Ramp.White.table hν (boxSum ν r)).ssa.cmi_mono
      (image_subset_image hY.1) (Subset.refl _) (truth_disjoint hTB)
  exact ⟨Y,W,⟨hY.1.trans hTv,hY.2⟩,⟨hW.1.trans hUv,hW.2⟩,
    hd.mono hY.1 hW.1,hYc _ _ _ hTs,hsmall⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle
end
