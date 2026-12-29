module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Buffer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.OffPlane

import Mathlib.Tactic.Positivity

/-! The buffered planar record and an off-plane report jointly screen
the two actual readings. The two physical boxes are fixed before the
lattice is refined. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle

open Filter Finset StatisticalMechanics Critical QFTInfra.Foundation
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Opening.Guard (Flat)
open NonGaussian (betaChi boxSum)
open Plane (place)
open Prior.Square (below)
open Window.Ramp (Panel truth)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery (location)
open Recovery.Block.Screen (region)
open Recovery.Block.Unit (Rectangular)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)

theorem buffered_retained {ν : Window.Ramp.Channel.State} (hν : IsFreeBoundaryState betaChi ν)
    {F X : Set ℂ} (hF : Sweep.Window F) (hX : Sweep.Window X) (ho : IsOpen X)
    (hFX : closure F ⊆ X) {τ : ℝ} (hτ : 0 < τ) :
    ∃ J₀ : ℕ, 1024 ≤ J₀ ∧ ∀ J : ℕ, J₀ ≤ J →
      ∃ (Dpos Dneg : Set (Point 2)) (ℓ H : ℝ), 0 < ℓ ∧ 0 < H ∧ Rectangular Dpos ∧ Rectangular Dneg ∧
        (∀ y ∈ Dpos, ∀ z ∈ Dneg ∪ {x : Point 2 | x 0 = 0}, ℓ ≤ dist y z) ∧
        (∀ y ∈ Dneg, ∀ z ∈ Dpos ∪ {x : Point 2 | x 0 = 0}, ℓ ≤ dist y z) ∧
        ∀ᶠ N : ℝ in atTop,
          ∀ hN : 0 < N, ∀ ω : Circle × ℂ, ω.2 ∈ Sweep.cell →
          ∀ (e : Site × Site) (S D : Finset Sweep.Site),
          sites ω (magnify N X) ⊆ S → S.image place ⊆ rect e →
          (∀ x ∈ rect e, place (below x) = x) →
          let r := ⌊N/(J:ℝ)⌋₊
          let a : Spacing := ⟨N⁻¹, inv_pos.mpr hN⟩
          let A := (sites ω (magnify N F)).image place
          let B := (D \ S).image place
          let Z := S.image place \ A
          let V := region A (800*r)
          V.image below ⊆ S ∧ Flat (B ∪ Z) ∧
          ∃ U : Panel, U.Fits V H ∧
            (U.support : Set Site) ⊆ (location a ⁻¹' Dpos) ∪ (location a ⁻¹' Dneg) ∧
            cmi (Window.Ramp.White.table hν (boxSum ν r)).H
              (truth B) (truth Z ∪ U.read) (truth A) ≤ τ := by
  obtain ⟨J₀,hJ₀,hb⟩ := buffered_reports hν hF hX ho hFX (show 0 < τ/4 by positivity)
  refine ⟨J₀,hJ₀,fun J hJ => ?_⟩
  have hJ₁ : 0 < J := by omega
  have hJ' : (0:ℝ) < J := Nat.cast_pos.mpr hJ₁
  obtain ⟨C,H,hC,hH,hbuffer⟩ := hb J hJ
  obtain ⟨w,hw,hw',htrim⟩ := trim_reports hν hC hH hτ
  obtain ⟨Dpos,Dneg,ℓ,hℓ,hpos,hneg,hgapPos,hgapNeg,hboxes⟩ := off_plane_boxes hJ₁ hC hw hw'
  have hdiv : Tendsto (fun N : ℝ => N/(J:ℝ)) atTop atTop := by
    simpa only [div_eq_inv_mul,id_eq] using tendsto_id.const_mul_atTop (inv_pos.mpr hJ')
  have hf : Tendsto (fun N : ℝ => ⌊N/(J:ℝ)⌋₊) atTop atTop := tendsto_nat_floor_atTop.comp hdiv
  refine ⟨Dpos,Dneg,ℓ,H,hℓ,hH,hpos,hneg,hgapPos,hgapNeg,?_⟩
  filter_upwards [hbuffer,hf.eventually htrim,eventually_ge_atTop (J:ℝ)] with N hb ht hNJ
  intro hN ω hω e S D hS he hp r a A B Z V
  obtain ⟨_,hV,hroom,hfar,hflat,Y,W,hY,hW,hd,h₁,h₂⟩ := hb ω hω e S D hS he hp
  obtain ⟨U,hU,hthin,hε⟩ := ht hroom (fun x hx => hflat x (mem_union_right _ hx)) hfar hY hW hd h₁ h₂
  exact ⟨hV,hflat,U,hU,fun x hx => hboxes N hN hNJ x (hroom (hU.1 hx)) (hthin x hx),hε⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle
end
