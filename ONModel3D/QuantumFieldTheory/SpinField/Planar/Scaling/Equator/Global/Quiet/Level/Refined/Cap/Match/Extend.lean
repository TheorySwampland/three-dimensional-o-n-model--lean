module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Match.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Row.Vector
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! The same Hilbert vector representing a stable polynomial fee
on bounded preparations represents it on every paired state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Match

open Filter Real Set
open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (expect expect_apply expect_star_mul)
open Quarter (Pairs test)
open Cap.Row (self)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B : VonNeumannAlgebra H} {Ω x a z : H} {Y : H →L[ℂ] H} {F : H → ℝ}
    {C k R : ℝ} {u : Cyclic B Ω} {v : Cyclic B.commutant Ω}

open Refined.Blend (Affine Polynomial)

local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

theorem projection (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (z : H) :
    ∃ (w : H) (Y : ℕ → self B), ‖w‖ ≤ ‖z‖ ∧
      Tendsto (fun n => Row.quarter u v (Y n)) atTop (𝓝 w) ∧
      ∀ X : self B.commutant, ⟪z,Row.opposite u v X⟫_ℝ = ⟪w,Row.opposite u v X⟫_ℝ := by
  let V := (LinearMap.range (Row.quarter u v)).topologicalClosure
  have hv : V.starProjection z ∈ closure (Set.range (Row.quarter u v)) := V.starProjection_apply_mem z
  obtain ⟨a,ha,ht⟩ := mem_closure_iff_seq_limit.mp hv
  have he (n : ℕ) : ∃ Y, Row.quarter u v Y = a n := ha n
  choose Y hY using he
  refine ⟨V.starProjection z,Y,V.norm_starProjection_apply_le _,?_,fun X => ?_⟩
  · simp only [hY]
    exact ht
  have hX : Row.opposite u v X ∈ V := Submodule.le_topologicalClosure _ (Image.in_range u v X)
  exact sub_eq_zero.mp ((inner_sub_left ..).symm.trans
    (Submodule.inner_left_of_mem_orthogonal hX (V.sub_starProjection_mem_orthogonal z)))

theorem extend {m : ℕ} (u : Cyclic B Ω) (v : Cyclic B.commutant Ω)
    (h : Affine B Ω F) (hΩ : ‖Ω‖ = 1) (hp : Polynomial B Ω F C m) (hC : 0 ≤ C)
    (hs : Transfer.Stable B Ω F) :
    ∃ w : H, ‖w‖ ≤ 162*C*Projection.budget m ∧ ∀ x a, ‖x‖ = 1 → Pairs u v x a 1 →
      F x = (⟪w,a⟫_ℂ).re := by
  let : Nontrivial H := ⟨Ω,0,norm_ne_zero_iff.mp (hΩ.trans_ne one_ne_zero)⟩
  obtain ⟨z,hz,_,he⟩ := Row.vector u v h hΩ hp hC
  obtain ⟨w,Z,hw,ht,hh⟩ := projection u v z
  refine ⟨w,hw.trans hz,fun x a hx ha => ?_⟩
  obtain ⟨V,_,_,_,hv,hu⟩ := sequence ha hΩ hx
  have hf := hs hx (fun n => (hv n).1.unit) (fun n => (hv n).2.1) hu
  have hg := weak ha (fun n => (hv n).1.remote) hu (fun n => (hv n).2.2) ht
  refine tendsto_nhds_unique_of_eventuallyEq hf ((Complex.continuous_re.tendsto _).comp hg) (.of_forall fun n => ?_)
  have hl := hh ⟨_,mul_mem (star_mem (hv n).1.remote) (hv n).1.remote,by simp⟩
  rw [real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ] at hl
  exact (he _ (hv n).1.remote).trans hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Match
end
