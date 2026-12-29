module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Transport.Pull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Joint.Pairing

/-! Identify coupled square errors with Hilbert distances for
arbitrary measurable representatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Transport

open MeasureTheory Filter
open Scaling.Selection.Letter.Packet.Field.Plane
open scoped RealInnerProductSpace Topology
open Separation.Transfer (Square)

variable {Ξ Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω]
  {ρ : Measure Ξ} {ν : Measure Ω}

theorem tendsto_iff {F : ℕ → Ξ → ℝ} {f : Ξ → ℝ}
    {u : ℕ → Lp ℝ 2 ρ} {x : Lp ℝ 2 ρ}
    (hu : ∀ n, ⇑(u n) =ᵐ[ρ] F n) (hx : ⇑x =ᵐ[ρ] f) :
    Tendsto u atTop (𝓝 x) ↔ Square ρ F f := by
  have hd (n) : dist (u n) x ^ 2 = ∫ ξ, (F n ξ - f ξ)^2 ∂ρ := by
    rw [dist_eq_norm,← real_inner_self_eq_norm_sq,L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (u n) x,hu n,hx] with ξ he h₁ h₂
    simp only [he,Pi.sub_apply,h₁,h₂,Real.inner_apply,sq]
  rw [tendsto_iff_dist_tendsto_zero]
  constructor
  · intro h
    refine ⟨(Lp.memLp x).ae_eq hx,fun n => (Lp.memLp _).ae_eq (hu n),?_⟩
    simpa only [hd,zero_pow (by decide : 2 ≠ 0)] using h.pow 2
  intro h
  have ht := h.limit
  simp_rw [← hd] at ht
  simpa only [Real.sqrt_zero,Real.sqrt_sq dist_nonneg] using ht.sqrt

theorem embedded {s : Ξ → Ω} (hs : MeasurePreserving s ρ ν) {X : Ω → ℝ}
    {x : Lp ℝ 2 ν} (he : ⇑x =ᵐ[ν] X) :
    ⇑(Lp.compMeasurePreservingₗᵢ ℝ s hs x) =ᵐ[ρ] X ∘ s :=
  (Lp.coeFn_compMeasurePreserving x hs).trans (hs.quasiMeasurePreserving.ae_eq_comp he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Transport
end
