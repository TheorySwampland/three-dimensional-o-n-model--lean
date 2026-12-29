module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Outward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.OffPlane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Screen
import Mathlib.Tactic.Positivity

/-! For separated windows the same off-plane report screens the two
spin readings with no true background record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle

open Filter Finset StatisticalMechanics Critical QFTInfra.Foundation
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Opening.Guard (Flat)
open NonGaussian (betaChi boxSum)
open Plane (place)
open Prior.Square (below below_place place_height)
open Window.Ramp (Panel truth truth_disjoint)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery (location)
open Recovery.Block
open Recovery.Block.Screen (region)
open Recovery.Block.Unit (Rectangular)
open Recovery.Relay.Screen (free)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Stress.Fixed.Construction.Displacement.Report.Layer.Ramp (mem_rect)

theorem empty_retained {ν : Window.Ramp.Channel.State} (hν : IsFreeBoundaryState betaChi ν)
    {F G X : Set ℂ} (hF : Sweep.Window F) (hG : Sweep.Window G) (hX : Sweep.Window X) (ho : IsOpen X)
    (hFX : closure F ⊆ X) (hXG : Disjoint X G) {τ : ℝ} (hτ : 0 < τ) :
    ∃ J₀ : ℕ, 1024 ≤ J₀ ∧ ∀ J : ℕ, J₀ ≤ J →
      ∃ (Dpos Dneg : Set (Point 2)) (ℓ H : ℝ), 0 < ℓ ∧ 0 < H ∧ Rectangular Dpos ∧ Rectangular Dneg ∧
        (∀ y ∈ Dpos, ∀ z ∈ Dneg ∪ {x : Point 2 | x 0 = 0}, ℓ ≤ dist y z) ∧
        (∀ y ∈ Dneg, ∀ z ∈ Dpos ∪ {x : Point 2 | x 0 = 0}, ℓ ≤ dist y z) ∧
        ∀ᶠ N : ℝ in atTop,
          ∀ hN : 0 < N, ∀ ω : Circle × ℂ, ω.2 ∈ Sweep.cell →
          let r := ⌊N/(J:ℝ)⌋₊
          let a : Spacing := ⟨N⁻¹, inv_pos.mpr hN⟩
          let A := (sites ω (magnify N F)).image place
          let B := (sites ω (magnify N G)).image place
          let V := region A (800*r)
          V.image below ⊆ sites ω (magnify N X) ∧ Disjoint V B ∧ Flat B ∧
          ∃ U : Panel, U.Fits V H ∧
            (U.support : Set Site) ⊆ (location a ⁻¹' Dpos) ∪ (location a ⁻¹' Dneg) ∧
            cmi (Window.Ramp.White.table hν (boxSum ν r)).H (truth B) U.read (truth A) ≤ τ := by
  obtain ⟨J₀,hJ₀,hs⟩ := sampled_support hF hX ho hFX
  refine ⟨J₀,hJ₀,fun J hJ => ?_⟩
  have hJ₁ : 0 < J := by omega
  obtain ⟨C,hC,hbox⟩ := fixed_screen_box hF hJ₁
  obtain ⟨H,hH,hrep⟩ := free hν (Cover.count C 400) (τ/4) (by positivity)
  obtain ⟨w,hw,hw',htrim⟩ := trim_reports hν hC hH hτ
  obtain ⟨Dpos,Dneg,ℓ,hℓ,hpos,hneg,hgapPos,hgapNeg,hboxes⟩ := off_plane_boxes hJ₁ hC hw hw'
  have hJ' : (0:ℝ) < J := Nat.cast_pos.mpr hJ₁
  have hdiv : Tendsto (fun N : ℝ => N/(J:ℝ)) atTop atTop := by
    simpa only [div_eq_inv_mul,id_eq] using tendsto_id.const_mul_atTop (inv_pos.mpr hJ')
  have hf : Tendsto (fun N : ℝ => ⌊N/(J:ℝ)⌋₊) atTop atTop := tendsto_nat_floor_atTop.comp hdiv
  let e : Site × Site := (![1,0,0],0)
  have he : rect e = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hx₀ := mem_rect.mp hx 0
    change 1 ≤ x 0 ∧ x 0 ≤ 0 at hx₀
    omega
  refine ⟨Dpos,Dneg,ℓ,H,hℓ,hH,hpos,hneg,hgapPos,hgapNeg,?_⟩
  filter_upwards [hf.eventually hrep,hf.eventually htrim,hf.eventually_ge_atTop 1,
    eventually_ge_atTop (J:ℝ)] with N hscreen ht hr hNJ
  intro hN ω hω r a A B V
  have hV : V.image below ⊆ sites ω (magnify N X) := hs J hJ N hN ω
  have hNG : Disjoint (sites ω (magnify N X)) (sites ω (magnify N G)) := by
    apply sites_disjoint (hX.magnify hN) (hG.magnify hN) _ ω
    exact Set.disjoint_image_of_injective (smul_right_injective ℂ hN.ne') hXG
  have hB : Disjoint V B := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx'
    have hu := hV (mem_image_of_mem below hx)
    rw [below_place] at hu
    exact Finset.disjoint_left.mp hNG hu hy
  have hflat : Flat B := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact place_height y
  have hroom : V ⊆ move 0 (box (C*r)) := hbox N hNJ ω hω (Set.Subset.rfl)
  have hA : A ⊆ move 0 (box (C*(400*r))) := by
    intro x hx
    have hx' := hroom (subset_region A (800*r) hx)
    have hzero : x ∈ move x (box 0) := Cover.mem_cube.mpr fun _ => by simp
    exact Cover.add hx' hzero (by
      simpa only [Nat.add_zero] using Nat.mul_le_mul_left C (show r ≤ 400*r by omega))
  obtain ⟨T,W,hT,hW,hTs,hWs,hd,hTv,hWv,hTr,hWr⟩ :=
    outward_shells (k := 100*r) (K := 400*r) (L := 400) e hA hr le_rfl (by omega)
      le_rfl le_rfl (by simpa only [show 2*(400*r)=800*r by omega] using hB)
  rw [show 2*(400*r)=800*r by omega] at hTv hWv
  rw [he,empty_sdiff] at hTr hWr
  obtain ⟨Y,hY,hYc⟩ := hscreen T hT ∅ hTr
  obtain ⟨L,hL,hLc⟩ := hscreen W hW ∅ hWr
  have hTB : Disjoint (region T (2*r)) B := hB.mono_left hTv
  let E := (Window.Ramp.White.table hν (boxSum ν r)).H
  have hsmall : cmi E (truth B) (truth ∅ ∪ L.read) (truth Y.support) ≤ τ/4 := by
    apply le_trans _ (hLc _ _ _ hWs)
    rw [cmi_symm E (truth B),cmi_symm E (truth B)]
    exact (Window.Ramp.White.table hν (boxSum ν r)).ssa.cmi_mono
      (image_subset_image hY.1) (Subset.refl _) (truth_disjoint hTB)
  obtain ⟨U,hU,hthin,hc⟩ := ht hroom (fun _ hx => (notMem_empty _ hx).elim) hB.symm
    ⟨hY.1.trans hTv,hY.2⟩ ⟨hL.1.trans hWv,hL.2⟩ (hd.mono hY.1 hL.1) (hYc _ _ _ hTs) hsmall
  refine ⟨hV,hB,hflat,U,hU,fun x hx => hboxes N hN hNJ x (hroom (hU.1 hx)) (hthin x hx),?_⟩
  simpa only [truth,image_empty,empty_union] using hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle
end
