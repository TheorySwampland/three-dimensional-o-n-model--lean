module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Opposite.Repeat
public import UniqueCFT.Conformal.Diamond.LocalPair
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith

/-! Averages in time of local graph pairs. They are smooth local pairs of a
slightly larger double cone, and they are dense. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation

open UniqueCFT.Diamond UniqueCFT.Diamond.Domain UniqueCFT.Geometry.Wedge UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground StandardAt)
open Complex Filter Set MeasureTheory
open scoped Topology ComplexConjugate ContDiff InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {T : Translation E} {R : ℝ → Motion E} {ρ s r t δ : ℝ} {x y Ω : E}
    {M : VonNeumannAlgebra E} {U : OneParameterUnitaryGroup E} {f : ℝ → ℝ}

/-- Graph pairs are adjoint to each other against the commutant. -/
theorem Pair.weak (hg : (x,y) ∈ Pair.graph M Ω) {B : E →L[ℂ] E} (hB : B ∈ M.commutant) :
    ⟪B Ω, x⟫_ℂ = ⟪y, star B Ω⟫_ℂ := by
  refine closure_minimal (s := vacuumPairs M Ω)
    (t := {p : E × E | ⟪B Ω, p.1⟫_ℂ = ⟪p.2, star B Ω⟫_ℂ}) ?_
    (isClosed_eq (by fun_prop) (by fun_prop)) hg
  rintro _ ⟨A,hA,rfl⟩
  change ⟪B Ω, A Ω⟫_ℂ = ⟪star A Ω, star B Ω⟫_ℂ
  have hc := VonNeumannAlgebra.mem_commutant_iff.mp hB (star A) (star_mem hA)
  have h₁ : ⟪B Ω, A Ω⟫_ℂ = ⟪star A (B Ω), Ω⟫_ℂ := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  rw [h₁, ← mul_apply_eq_comp, hc, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint B,
    ContinuousLinearMap.adjoint_inner_right]

theorem smooth_window (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hh : δ ≠ 0) (x : E) :
    SmoothVector U (window U f δ x) := by
  refine smooth_of_closed (fun a => ∃ (g : ℝ → ℝ) (c : ℝ), ContDiff ℝ ∞ g ∧
    HasCompactSupport g ∧ a = c • window U g δ x) ?_ ⟨f, 1, hf, hc, (one_smul _ _).symm⟩
  rintro _ ⟨g, c, hg, hs, rfl⟩
  refine ⟨_, ⟨deriv g, c * (-δ⁻¹), (contDiff_infty_iff_deriv.mp hg).2, hs.deriv, rfl⟩, ?_⟩
  simp only [ContinuousLinearMap.map_smul_of_tower, mul_smul]
  exact (hasDerivAt_window U (hg.of_le (by simp)) hs hh x).const_smul c

theorem Pair.window (hM : StandardAt M Ω) (hf : Continuous f) (hc : HasCompactSupport f)
    (hg : ∀ s, f s ≠ 0 → (U.U (δ*s) x, U.U (δ*s) y) ∈ Pair.graph M Ω) :
    (Domain.window U f δ x, Domain.window U f δ y) ∈ Pair.graph M Ω := by
  refine (Pair.graph_iff hM.1 hM.2).mpr (graph_of_local_pair hM.1 hM.2 fun B hB hs => ?_)
  rw [Domain.window, Domain.window, ← integral_inner (integrable_window U hf hc δ x),
    ← inner_conj_symm, ← integral_inner (integrable_window U hf hc δ y), ← integral_conj]
  refine integral_congr_ae (.of_forall fun s => ?_)
  change ⟪B Ω, f s • U.U (δ*s) x⟫_ℂ = conj ⟪B Ω, f s • U.U (δ*s) y⟫_ℂ
  rw [inner_conj_symm]
  by_cases h₀ : f s = 0
  · rw [h₀, zero_smul, zero_smul, inner_zero_left, inner_zero_right]
  · have hw := Pair.weak (Pair.real (f s) (hg s h₀)) hB
    rwa [hs.star_eq] at hw

theorem Pair.shift (S : Space G T R) {O : Set Point} (hO : (fun p => p + t • unit) '' core ρ ⊆ O)
    (hg : (x,y) ∈ Pair.graph (G.net.alg (core ρ)) G.vacuum) :
    ((along T unit).U t x, (along T unit).U t y) ∈ Pair.graph (G.net.alg O) G.vacuum := by
  refine map_mem_closure (f := fun p : E × E => ((along T unit).U t p.1, (along T unit).U t p.2))
    (by fun_prop) hg ?_
  rintro _ ⟨A,hA,rfl⟩
  refine Fits.pair S.fixed (t • unit) ?_ hA
  rw [UniqueCFT.Modular.Table.translate_eq S.covariant]
  exact G.net.mono hO

theorem core_translate (ρ t : ℝ) : (fun p => p + t • unit) '' core ρ ⊆ core (ρ+|t|) := by
  rintro _ ⟨p,hp,rfl⟩
  exact ball_core t ρ ⟨p,hp,rfl⟩

namespace Speed

variable (h : Speed G T)

include h

theorem core_standard (hρ : 0 < ρ) : StandardAt (G.net.alg (core ρ)) G.vacuum := by
  have hb := h.ball 0 ρ hρ
  rwa [show Dilation.ball 0 ρ = core ρ by simp [Dilation.ball]] at hb

/-- Averages of a pair over a short time window. -/
theorem exists_window (S : Space G T R) (hρ : 0 < ρ) (hr : ρ < r)
    (hg : (x,y) ∈ Pair.graph (G.net.alg (core ρ)) G.vacuum) :
    ∃ u v : ℕ → E, (∀ n, Local G T r (u n) (v n)) ∧ Tendsto u atTop (𝓝 x) ∧
      Tendsto v atTop (𝓝 y) ∧ ∀ n, ‖u n‖ ≤ ‖x‖ ∧ ‖v n‖ ≤ ‖y‖ := by
  let b : ContDiffBump (0:ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩
  let f := b.normed volume
  have hf : ContDiff ℝ ∞ f := b.contDiff_normed
  have hc : HasCompactSupport f := b.hasCompactSupport_normed
  have hi : ∫ s, f s = 1 := b.integral_normed
  let d (n : ℕ) : ℝ := (r-ρ) * (1/2)^n
  have hd (n : ℕ) : 0 < d n := mul_pos (by linarith) (by positivity)
  have hd' (n : ℕ) : d n ≤ r-ρ :=
    mul_le_of_le_one_right (by linarith) (pow_le_one₀ (by norm_num) (by norm_num))
  have hl : Tendsto d atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall hd⟩
    simpa [d] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (r-ρ)
  have hn (z : E) (n : ℕ) : ‖window (along T unit) f (d n) z‖ ≤ ‖z‖ := by
    refine (norm_window _ _ _ _).trans_eq ?_
    simp only [abs_of_nonneg (b.nonneg_normed _), f]
    rw [show ∫ s, b.normed volume s = 1 from hi, one_mul]
  refine ⟨fun n => window (along T unit) f (d n) x, fun n => window (along T unit) f (d n) y,
    fun n => ⟨?_, smooth_window hf hc (hd n).ne' x, smooth_window hf hc (hd n).ne' y⟩,
    (window_tendsto _ hf.continuous hc hi x).comp hl,
    (window_tendsto _ hf.continuous hc hi y).comp hl, fun n => ⟨hn x n, hn y n⟩⟩
  refine Pair.window (h.core_standard (hρ.trans hr)) hf.continuous hc fun s hs => ?_
  refine Pair.shift S ((core_translate ρ _).trans (core_mono ?_)) hg
  have hs' : |s| < 1 := by
    have hm : s ∈ Function.support f := hs
    rw [b.support_normed_eq] at hm
    simpa using hm
  rw [abs_mul, abs_of_pos (hd n)]
  linarith [hd' n, mul_le_of_le_one_right (hd n).le hs'.le]

/-- Smooth local vectors are dense. -/
theorem local_dense (S : Space G T R) (hρ : 0 < ρ) :
    Dense {x | ∃ y, Local G T ρ x y} := by
  have hp := half_pos hρ
  intro z
  refine closure_minimal ?_ isClosed_closure
    (G.cyclic (core (ρ/2)) (core_open _) (core_nonempty hp) z)
  rintro _ ⟨A,rfl⟩
  obtain ⟨u,v,hl,hu,-,-⟩ := h.exists_window S hp (half_lt_self hρ)
    (subset_closure ⟨A.val, A.property, rfl⟩ :
      (A.val G.vacuum, star A.val G.vacuum) ∈ Pair.graph _ G.vacuum)
  exact mem_closure_of_tendsto hu (.of_forall fun n => ⟨v n, hl n⟩)

end Speed
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation
end
