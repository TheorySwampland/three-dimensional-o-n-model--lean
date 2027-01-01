module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Signal.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Image.Represent

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Limit.Weak

/-! Recovery of the complex pairing by self-adjoint physical rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Signal


open Cap.Row (self)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.PulseWord.Algebra (expect expect_apply)
open Filter
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω x a : H} {B : VonNeumannAlgebra H} {K : Submodule ℂ H} {U : Motion H}
    {F : H → ℝ} {C : ℝ} {u : Cyclic B Ω} {v : Cyclic B.commutant Ω}

local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

theorem weak (h : Quarter.Pairs u v x a 1) (hΩ : ‖Ω‖ = 1) (hx : ‖x‖ = 1)
    (z : H) (w : H) (he : ∀ Y : self B.commutant,
      ⟪z,Row.opposite u v Y⟫_ℝ = ⟪w,Row.opposite u v Y⟫_ℝ) :
    ⟪z,a⟫_ℝ = ⟪w,a⟫_ℝ := by
  let : Nontrivial H := ⟨Ω,0,norm_ne_zero_iff.mp (hΩ.trans_ne one_ne_zero)⟩
  obtain ⟨V,_,_,_,hv,ht⟩ := Match.sequence h hΩ hx
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨b,hb⟩ := Selection.Return.exists_weak_limit U (fun n => Gap.start u v (V n))
    (.of_forall fun n => (hv n).2.2)
  have ha : a = b := by
    apply Nest.unique (r := u) (t := v)
    intro Y hy
    rw [← inner_conj_symm a,← inner_conj_symm b]
    congr 1
    let L := (innerSL ℂ (Quarter.test u v Y (Real.pi/2))).restrictScalars ℝ
    have hp : Tendsto (fun n => expect (V n Ω) Y) atTop (𝓝 (expect x Y)) := by
      simp only [expect_apply]
      exact ht.inner ((Y.continuous.tendsto x).comp ht)
    have hh : Tendsto (fun n => L (Gap.start u v (V n))) (U : Filter ℕ) (𝓝 (L a)) := by
      have h₁ := h Y hy
      rw [Complex.ofReal_one,one_mul] at h₁
      rw [h₁] at hp
      refine (hp.mono_left hu).congr fun n => ?_
      simpa only [Complex.ofReal_one,one_mul] using! Gap.pairing u v (hv n).1.remote Y hy
    exact Complex.ext (tendsto_nhds_unique (Complex.continuous_re.continuousAt.tendsto.comp hh)
      (hb (Complex.reCLM.comp L))) (tendsto_nhds_unique
      (Complex.continuous_im.continuousAt.tendsto.comp hh) (hb (Complex.imCLM.comp L)))
  rw [ha]
  exact tendsto_nhds_unique_of_eventuallyEq (hb (innerSL ℝ z)) (hb (innerSL ℝ w))
    (.of_forall fun n => he ⟨_,mul_mem (star_mem (hv n).1.remote) (hv n).1.remote,by simp⟩)

structure Represents (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (K : Submodule ℂ H)
    (F : H → ℝ) (w : H) (Z : ℕ → self B) : Prop where
  converges : Tendsto (fun n => Row.quarter u v (Z n)) atTop (𝓝 w)
  reads : ∀ x a, Quarter.Pairs u v x a 1 → ‖x‖ = 1 → a ∈ K → ⟪w,a⟫_ℂ = (F x : ℂ)

theorem Estimate.represents (h : Estimate u v U K F C) (hc : 0 ≤ C) (hΩ : ‖Ω‖ = 1) :
    ∃ w Z, Represents u v K F w Z := by
  obtain ⟨z,hz⟩ := h.extension hc
  obtain ⟨w,Z,ht,he⟩ := Image.project u v z
  refine ⟨w,Z,ht,fun x a hp hx ha => ?_⟩
  rw [hz x a hp hx ha]
  change _ = (⟪z,a⟫_ℝ:ℂ)
  rw [weak hp hΩ hx z w he]
  let : Nontrivial H := ⟨Ω,0,norm_ne_zero_iff.mp (hΩ.trans_ne one_ne_zero)⟩
  obtain ⟨V,_,_,_,hv,hu⟩ := Match.sequence hp hΩ hx
  have hh := Match.weak hp (fun n => (hv n).1.remote) hu (fun n => (hv n).2.2) ht
  rw [real_inner_eq_re_inner ℂ]
  refine tendsto_nhds_unique_of_eventuallyEq hh (((Complex.continuous_re.tendsto _).comp hh).ofReal)
    (.of_forall fun n => ?_)
  have h₁ := Image.real u v ht ⟨_,mul_mem (star_mem (hv n).1.remote) (hv n).1.remote,by simp⟩
  rw [real_inner_eq_re_inner ℂ] at h₁
  exact h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Signal
end
