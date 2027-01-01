module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Distance.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Shift.Physical
import Mathlib.Tactic.Linarith

/-! Apply off-center estimates in both orientations using only the physical corrections at the two measured sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame PositiveSource dyadicCost)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Equator.Quiet.Profile (Primitive)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (coefficient)
open Asymmetric (Decay vacuum)

namespace Distance

variable {F : Frame} {g : Primitive.Control} {B d r u v w b M C a q l σ K H G x : ℝ}
    {z : Site} {f k ω : Point 2 → ℝ}
    {S : Shell F.ν B g} {W : Window} {c : Point 2}
    {A D R X L t p ε δ β : ℝ} {J : Site → ℝ} {i : Fin 3}


structure Costs (F : Frame) (W : Window) (a B σ δ ε A t X : ℝ) : Prop where
  large : 1 ≤ X
  range : 1 ≤ t
  band : δ ∈ Ioc (0:ℝ) (1/2)
  single : ∀ {c f ω}, PositiveSource f B → Decay σ A c f → depth c ≤ W.L →
    ∀ z, ‖F.position z‖ ≤ 4*W.L →
      ∀ H ≥ (1:ℝ), |F.correction 1 z ω| ≤ H*a →
        ∀ u ∈ Icc W.v W.u, |F.one u z f ω| ≤ X*a*H*(depth (F.position z-c))^(-4-δ)
  direct : ∀ {c f ω}, PositiveSource f B → Decay σ A c f →
    ∀ z, ‖F.position z‖ ≤ 4*W.L → t*depth c ≤ ‖F.position z‖ →
      ∀ H ≥ (1:ℝ), |F.correction 1 0 ω| ≤ H*a → |F.correction 1 z ω| ≤ H*a →
        ∀ u ∈ Icc W.v W.u, ∀ v ∈ Icc W.v W.u,
          |F.pair u v z f ω - vacuum F z| ≤
            X*a^2*H^2*(depth c)^(-3+δ)*‖F.position z‖^(-4-8*δ)
  middle : ∀ {c f ω}, PositiveSource f B → Decay σ A c f → X ≤ depth c →
    ∀ z, ‖F.position z‖ ≤ 4*W.L → depth c/(2*t) ≤ depth (F.position z-c) →
      depth c/(2*t) ≤ ‖F.position z‖ → ‖F.position z‖ ≤ t*depth c →
      ∀ H ≥ (1:ℝ), |F.correction 1 0 ω| ≤ H*a → |F.correction 1 z ω| ≤ H*a →
        |Sparse.rawPair F W f ω z| ≤ X*a^2*H^2*(depth c)^(-7-ε)

variable (e : Costs F W a B σ δ ε A t X)
include e

theorem Costs.apply (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hf : PositiveSource f B) (hs : Decay σ A c f)
    (hX : X ≤ depth c) (hc : depth c ≤ W.L) (hz : ‖F.position z‖ ≤ 4*W.L)
    (hw : W.v ≤ W.u) (hH : 1 ≤ H)
    (h₀ : |F.correction 1 0 ω| ≤ H*a) (h₁ : |F.correction 1 z ω| ≤ H*a) :
    Premise F W f ω c z a H X t δ ε := by
  have hu : W.u ∈ Icc W.v W.u := ⟨hw,le_rfl⟩
  have hv : W.v ∈ Icc W.v W.u := ⟨le_rfl,hw⟩
  have he : ‖F.position 0‖ ≤ 4*W.L := by
    rw [Frame.position_zero,norm_zero]
    linarith only [hc,depth_one c]
  refine ⟨e.large,e.range,e.band,?_,e.single hf hs hc z hz H hH h₁ _ hv,
    fun h => e.direct hf hs z hz h H hH h₀ h₁ _ hu _ hv,?_,?_⟩
  · have hm := e.single hf hs hc 0 he H hH h₀ _ hu
    simpa only [Frame.position_zero,zero_sub,depth,norm_neg] using hm
  · intro h
    have hj : depth (c-F.position z) = depth (F.position z-c) := by rw [depth,depth,norm_sub_rev]
    have hh : ‖F.position (-z)‖ = ‖F.position z‖ := by rw [Frame.position_neg,norm_neg]
    have hb := Shift.correction F z 0 1 ω
    have hd := Shift.correction F z (-z) 1 ω
    rw [zero_add] at hb
    rw [neg_add_cancel] at hd

    have hy := e.direct (Kernel.Joint.source hf F z) (Shift.decay hs F z) (-z)
      (hh.trans_le hz) (by rw [hh,hj]; exact h) H hH (ω := Kernel.Joint.pull F z ω)
      (by rw [← hb]; exact h₁) (by rw [← hd]; exact h₀) _ hv _ hu
    rw [hh,hj,Shift.symmetric hν hA] at hy
    rw [Shift.pair hν hρ hA hf]
    exact hy
  intro hy hr ht
  exact e.middle hf hs hX z hz hy hr ht H hH h₀ h₁

end Distance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
