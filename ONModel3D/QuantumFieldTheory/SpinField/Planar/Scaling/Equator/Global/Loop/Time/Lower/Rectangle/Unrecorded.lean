module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Screen

/-! The same nested reports screen the joint reading without a fixed
planar record. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle

open Filter Finset StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open NonGaussian (betaChi boxSum)
open Window.Ramp (Panel truth)
open Plane (place)
open Recovery.Block.Screen (region)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Stress.Fixed.Construction.Displacement.Report.Layer.Ramp (mem_rect)

theorem sampled_reports_empty {ν : Window.Ramp.Channel.State} (hν : IsFreeBoundaryState betaChi ν)
    {F G : Set ℂ} (hF : Sweep.Window F) (hG : Sweep.Window G)
    (hsep : Disjoint (closure F) (closure G)) {ε : ℝ} (hε : 0 < ε) :
    ∃ J₀ : ℕ, 1024 ≤ J₀ ∧ ∀ J : ℕ, J₀ ≤ J →
      ∃ H : ℝ, 0 < H ∧ ∀ᶠ N : ℝ in atTop, ∀ ω : Circle × ℂ, ω.2 ∈ cell →
        let r := ⌊N/(J:ℝ)⌋₊
        let A := (sites ω (magnify N F)).image place
        let B := (sites ω (magnify N G)).image place
        let V := region A (800*r)
        let E := (Window.Ramp.White.table hν (boxSum ν r)).H
        ∃ Y W : Panel, Y.Fits V H ∧ W.Fits V H ∧ Disjoint Y.support W.support ∧
          cmi E (truth B) Y.read (truth A) ≤ ε ∧
          cmi E (truth Y.support) W.read (truth A) ≤ ε := by
  let e : Site × Site := (![1,0,0],0)
  have he : rect e = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have h := mem_rect.mp hx 0
    change 1 ≤ x 0 ∧ x 0 ≤ 0 at h
    omega
  obtain ⟨J₀,hJ₀,hrep⟩ := sampled_reports hν hF hG hsep hε
  refine ⟨J₀,hJ₀,fun J hJ => ?_⟩
  obtain ⟨H,hH,hr⟩ := hrep J hJ
  refine ⟨H,hH,hr.mono fun N hn ω hω => ?_⟩
  simpa only [he,empty_sdiff,truth,image_empty,empty_union] using hn ω hω e

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle
end
