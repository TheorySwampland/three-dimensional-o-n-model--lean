module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Distance.Setting

/-! Choose each wall estimate before specializing at a particular frame. -/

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


variable {ν : Construction.Mesh.Grid.Law} {e m ξ α U η T j K₀ C₀ C₁ K₁ : ℝ}
open Filter


variable {Y : Shell ν B g}
    {u₁ u₂ : (F : Frame) → ν = F.ν → Window → ℝ → ℝ → ℝ → ℝ → ℝ → Prop}

theorem Each.merge (h : Each Y e p D u₁) (k : Each Y e p D u₂) :
    Each Y e p D (fun F he W M a q l m => u₁ F he W M a q l m ∧ u₂ F he W M a q l m) := by
  obtain ⟨N,h⟩ := h
  obtain ⟨L,k⟩ := k
  exact ⟨max N L,fun F he W M a q l m ht hm hw hs =>
    ⟨h F he W M a q l m ((le_max_left ..).trans ht) hm hw hs,
     k F he W M a q l m ((le_max_right ..).trans ht) hm hw hs⟩⟩

theorem one (h : Asymmetric.Single Y δ) :
    ∃ C ≥ (1:ℝ), ∃ E > (0:ℝ), ∀ e ∈ Ioc (0:ℝ) E,
      ∀ p ∈ Ioc (0:ℝ) e, ∀ D ≥ (1:ℝ), ∃ K ≥ (1:ℝ),
        Each Y e p D (fun F _ W _ a _ _ _ => One F W a B Y.σ δ K C) := by
  obtain ⟨C,hC,E,hE,h⟩ := h
  refine ⟨C,hC,E,hE,fun e he p hp D hD => ?_⟩
  obtain ⟨K,hK,N,h⟩ := h e he p ⟨hp.1,hp.2.trans he.2⟩ D hD
  refine ⟨K,hK,N,?_⟩
  intro F hF W M a q l m hn _ hw hs A hA c f ω hf hd z hz hc H hH h₀ v hv
  exact h F hF W M a q l m hn hw hs.domain hs.field hs.outer hs.tiny hs.extra
    A hA c f ω hf hd z hz hc H hH h₀ v ⟨hw.aperture.trans hv.1,hv.2⟩

theorem direct (h : Asymmetric.Target Y δ) :
    ∃ C ≥ (1:ℝ), ∃ E > (0:ℝ), ∀ e ∈ Ioc (0:ℝ) E,
      ∀ p ∈ Ioc (0:ℝ) e, ∀ D ≥ (1:ℝ), ∃ K ≥ (1:ℝ),
        Each Y e p D (fun F _ W _ a _ _ _ => Direct F W a B Y.σ δ K C) := by
  obtain ⟨C,hC,E,hE,h⟩ := h
  refine ⟨C,hC,E,hE,fun e he p hp D hD => ?_⟩
  obtain ⟨K,hK,N,h⟩ := h e he p ⟨hp.1,hp.2.trans he.2⟩ D hD
  refine ⟨K,hK,N,?_⟩
  intro F hF W M a q l m hn _ hw hs A hA c f ω hf hd z hz H hH h₀ h₁ u hu v hv
  exact h F hF W M a q l m hn hw hs.domain hs.field hs.outer hs.tiny hs.extra
    A hA c f ω hf hd z hz H hH h₀ h₁ u ⟨hw.aperture.trans hu.1,hu.2⟩ v ⟨hw.aperture.trans hv.1,hv.2⟩

theorem joined (h : Separated.Target Y δ) (hx : 1 ≤ x) :
    ∃ C ≥ (1:ℝ), ∃ E > (0:ℝ), ∀ e ∈ Ioc (0:ℝ) E,
      ∀ p ∈ Ioc (0:ℝ) e, ∀ D ≥ (1:ℝ), ∀ t ≥ (1:ℝ), ∃ K ≥ (1:ℝ),
        Each Y e p D (fun F _ W _ a _ _ _ => Joined F W a B Y.σ δ K C t x) := by
  obtain ⟨C,hC,E,hE,h⟩ := h x hx
  refine ⟨C,hC,E,hE,fun e he p hp D hD t ht => ?_⟩
  obtain ⟨K,hK,N,h⟩ := h e he p ⟨hp.1,hp.2.trans he.2⟩ D hD t ht
  refine ⟨K,hK,N,?_⟩
  intro F hF W M a q l m hn _ hw hs A hA c f ω hf hd z R hc hy hz hr hW H hH h₀ h₁
  exact h F hF W M a q l m hn hw hs.domain hs.field hs.outer hs.tiny hs.extra
    A hA c f ω hf hd z hc hy hz hr hW H hH h₀ h₁ W.u ⟨hw.aperture.trans hw.inner,le_rfl⟩ W.v ⟨hw.aperture,hw.inner⟩

end Distance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
