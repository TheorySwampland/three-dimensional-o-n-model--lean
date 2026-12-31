module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Perturb.Closure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Perturb.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Lower
public import UniqueCFT.Conformal.Modular.Tomita

/-! Vacuum entropy in the reverse order gives cyclicity of the limiting exponential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Standard

open Complex Filter Set
open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Perturb
open scoped Topology ComplexConjugate InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω : H} {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}

open NormedSpace (normalize norm_normalize)
open Level.Relative (separating_of_finite)

variable {ξ : H} {b : ℝ}

theorem unnormalize (h : Cyclic M (normalize ξ)) : Cyclic M ξ := by
  intro x
  refine closure_mono ?_ (h x)
  rintro _ ⟨A,rfl⟩
  refine ⟨⟨(‖ξ‖⁻¹ : ℂ) • A.val,M.toStarSubalgebra.smul_mem A.property _⟩,?_⟩
  change ((‖ξ‖⁻¹ : ℂ) • A.val) ξ = A.val (normalize ξ)
  rw [_root_.smul_apply,NormedSpace.normalize,← Complex.ofReal_inv,← Complex.coe_smul,map_smul]

theorem limit {V A W : ℕ → ℂ → H →L[ℂ] H}
    (T : ∀ n, Twist h h' (fun z => -V n z) (A n) (W n)) (hΩ : ‖Ω‖ = 1) (hz : ξ ≠ 0)
    (hy : Tendsto (fun n => A n (Real.pi * I) Ω) atTop (𝓝 ξ))
    (hb : Tendsto (fun n => charge (V n 0) Ω) atTop (𝓝 b)) :
    Cyclic M (normalize ξ) := by
  let y := fun n => A n (Real.pi * I) Ω
  let a := fun n => Real.log ‖y n‖ / Real.pi
  have hn (n : ℕ) : y n ≠ 0 := (T n).vector_ne_zero hΩ _
  have ha : Tendsto a atTop (𝓝 (Real.log ‖ξ‖ / Real.pi)) :=
    (hy.norm.log (norm_ne_zero_iff.mpr hz)).div_const _
  obtain ⟨C,hC⟩ := ((ha.sub hb).const_mul (2 * Real.pi)).bddAbove_range
  have he (n : ℕ) : shiftedCocycle (A n) (a n) (Real.pi * I) Ω = normalize (y n) :=
    shifted_normalize (A n) (hn n)
  have p (n : ℕ) := (T n).scalar (a n)
  have hx : Tendsto (fun n => shiftedCocycle (A n) (a n) (Real.pi * I) Ω) atTop
      (𝓝 (normalize ξ)) := ((hy.norm.inv₀ (norm_ne_zero_iff.mpr hz)).smul hy).congr fun n => (he n).symm
  have hs := (Level.Relative.lower (M := M) (C := C) tendsto_const_nhds hx (fun _ => hΩ)
    (fun n => (congrArg norm (he n)).trans (norm_normalize (hn n))) hΩ (norm_normalize hz)
    (fun n => ((p n).relative_last hΩ).1) (.of_forall fun n => by
      rw [((p n).relative_last hΩ).2]
      change 2 * Real.pi * charge (shiftedOrbit (fun z => -V n z) (a n) 0) Ω ≤ C
      rw [shifted_charge _ _ hΩ]
      exact hC ⟨n,rfl⟩)).1
  have hJ : (modularConjugation (standard h h')).act (normalize ξ) = normalize ξ :=
    tendsto_nhds_unique (((modularConjugation (standard h h')).act.continuous.tendsto _).comp hx)
      (hx.congr fun n => (p n).conjugate_fixed.symm)
  exact cyclic_of_mirror h h' hJ (separating_of_finite h' hs)

theorem joint {Z : ℕ → H} {B : ℕ → H →L[ℂ] H} (hΩ : ‖Ω‖ = 1) (hz : ξ ≠ 0)
    (ha : ∀ n, readings ξ Ω (Z n) (B n) ∈ attainable h h' ξ)
    (hy : Tendsto Z atTop (𝓝 ξ))
    (hb : Tendsto (fun n => charge (B n) Ω) atTop (𝓝 b)) :
    Cyclic M (normalize ξ) := by
  let S := {p : H × ℝ | ∃ V A W : ℂ → H →L[ℂ] H, Twist h h' (fun z => -V z) A W ∧
    (A (Real.pi * I) Ω,charge (V 0) Ω) = p}
  have hh (n : ℕ) : (Z n,charge (B n) Ω) ∈ closure S := by
    obtain ⟨q,hq,hlim⟩ := mem_closure_iff_seq_limit.mp (ha n)
    refine mem_closure_of_tendsto (hlim.fst_nhds.prodMk_nhds hlim.snd_nhds.snd_nhds.snd_nhds)
      (.of_forall fun m => ?_)
    obtain ⟨V,A,W,hT,he⟩ := hq m
    exact ⟨V,A,W,hT,congrArg (fun x => (x.1,x.2.2.2)) he⟩
  have he := isClosed_closure.mem_of_tendsto (hy.prodMk_nhds hb) (.of_forall hh)
  obtain ⟨q,hq,hlim⟩ := mem_closure_iff_seq_limit.mp he
  choose V A W T he using hq
  have hu : Tendsto (fun n => (A n (Real.pi * I) Ω,charge (V n 0) Ω)) atTop (𝓝 (ξ,b)) :=
    hlim.congr fun n => (he n).symm
  exact limit T hΩ hz hu.fst_nhds hu.snd_nhds

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Standard
end
