module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Dynamics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Density and compression tests at a fixed heat time -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Ultra.Flow

open Filter Set Complex
open scoped Topology InnerProductSpace ComplexConjugate

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
  (D : Flow E) (V : Ultrafilter ι)

private theorem heat_selfAdjoint {t : ℝ} (ht : 0 ≤ t) :
    star (D.dynamics V ((t : ℂ) * I)) = D.dynamics V ((t : ℂ) * I) := by
  have h := D.dynamics_star V (z := (t : ℂ) * I) (by simpa using ht)
  simpa only [map_mul, conj_ofReal, conj_I, mul_neg, neg_neg] using h.symm

private theorem heat_half_zero {t : ℝ} (ht : 0 ≤ t) (x : D.regular V)
    (hx : D.dynamics V ((t : ℂ) * I) x = 0) :
    D.dynamics V (((t / 2 : ℝ) : ℂ) * I) x = 0 := by
  let w : ℂ := ((t / 2 : ℝ) : ℂ) * I
  let H := D.dynamics V w
  have ht' : 0 ≤ t / 2 := div_nonneg ht (by norm_num)
  have hw : 0 ≤ w.im := by simpa [w] using ht'
  have hww : w + w = (t : ℂ) * I := by
    dsimp only [w]
    rw [← add_mul, ← Complex.ofReal_add, show t / 2 + t / 2 = t by ring]
  have hcomp := D.dynamics_add V hw hw
  rw [hww] at hcomp
  have hzero : H (H x) = 0 := by
    change (D.dynamics V w * D.dynamics V w) x = 0
    rw [← hcomp]
    exact hx
  apply (inner_self_eq_zero (𝕜 := ℂ)).1
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    show star H = H from D.heat_selfAdjoint V ht', hzero, inner_zero_right]

/-- Every strictly positive heat time has dense range on the regular space. -/
theorem dense_heat {s : ℝ} (hs : 0 < s) :
    DenseRange (D.dynamics V ((s : ℂ) * I)) := by
  let T := D.dynamics V ((s : ℂ) * I)
  have hker (x : D.regular V) (hx : T x = 0) : x = 0 := by
    let t (j : ℕ) := s * (1 / 2 : ℝ) ^ j
    let z (j : ℕ) := ((t j : ℝ) : ℂ) * I
    have ht (j : ℕ) : 0 ≤ t j := mul_nonneg hs.le (pow_nonneg (by norm_num) j)
    have hz (j : ℕ) : D.dynamics V (z j) x = 0 := by
      induction j with
      | zero => simpa [z, t] using hx
      | succ j ih =>
        have hstep : t (j + 1) = t j / 2 := by
          dsimp only [t]
          rw [pow_succ]
          ring
        simpa only [z, hstep] using
          D.heat_half_zero V (ht j) x (show D.dynamics V (z j) x = 0 from ih)
    have htlim : Tendsto t atTop (𝓝 0) := by
      simpa only [t, mul_zero] using
        (tendsto_const_nhds (x := s)).mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num))
    have hclim : Tendsto (fun j => (t j : ℂ)) atTop (𝓝 0) := by
      change Tendsto (ofReal ∘ t) atTop (𝓝 0)
      simpa only [ofReal_zero] using (continuous_ofReal.tendsto 0).comp htlim
    have hzlim : Tendsto z atTop (𝓝[{w : ℂ | 0 ≤ w.im}] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun j => ?_⟩
      · simpa only [z, zero_mul] using hclim.mul_const I
      · show 0 ≤ (z j).im
        simpa [z] using ht j
    have hxlim : Tendsto (fun j => D.dynamics V (z j) x) atTop (𝓝 x) := by
      have h := (D.dynamics_continuous V x 0 (by simp)).tendsto.comp hzlim
      change Tendsto ((fun w : ℂ => D.dynamics V w x) ∘ z) atTop (𝓝 x)
      simpa only [dynamics_zero, one_apply_eq_self] using h
    exact tendsto_nhds_unique hxlim (tendsto_const_nhds.congr fun j => (hz j).symm)
  have horth : T.rangeᗮ = ⊥ := by
    rw [T.orthogonal_range, ← ContinuousLinearMap.star_eq_adjoint,
      show star T = T from D.heat_selfAdjoint V hs.le]
    exact LinearMap.ker_eq_bot'.mpr hker
  change Dense (T.range : Set (D.regular V))
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_orthogonal_eq_closure,
    horth, Submodule.bot_orthogonal_eq_top]

/-- Matrix coefficients at a single positive heat time determine the compressed
operator on the regular space. -/
theorem project_on_regular_at {s : ℝ} (hs : 0 < s) {R S : Space V E →L[ℂ] Space V E}
    (h : ∀ x y : Space V E,
      ⟪D.evolution V ((s : ℂ) * I) x, R (D.evolution V ((s : ℂ) * I) y)⟫_ℂ =
        ⟪D.evolution V ((s : ℂ) * I) x, S (D.evolution V ((s : ℂ) * I) y)⟫_ℂ)
    (v : D.regular V) :
    (D.regular V).orthogonalProjectionOnto (R v.val) =
      (D.regular V).orthogonalProjectionOnto (S v.val) := by
  let l := (D.regular V).subtypeL
  have hc (A : Space V E →L[ℂ] Space V E) :
      Continuous (fun p : D.regular V × D.regular V => ⟪l p.1, A (l p.2)⟫_ℂ) := by fun_prop
  have him : 0 ≤ ((s : ℂ) * I).im := by simpa using hs.le
  have he (x y : D.regular V) : ⟪l x, R (l y)⟫_ℂ = ⟪l x, S (l y)⟫_ℂ := by
    refine (D.dense_heat V hs).induction_on₂ (isClosed_eq (hc R) (hc S)) ?_ x y
    intro a b
    change ⟪(D.dynamics V ((s : ℂ) * I) a).val, R (D.dynamics V ((s : ℂ) * I) b).val⟫_ℂ =
      ⟪(D.dynamics V ((s : ℂ) * I) a).val, S (D.dynamics V ((s : ℂ) * I) b).val⟫_ℂ
    simpa only [D.dynamics_apply V him] using h a.val b.val
  apply ext_inner_left ℂ
  intro x
  simp only [(D.regular V).inner_orthogonalProjectionOnto_eq_of_mem_left]
  exact he x v

theorem multiply_at {s : ℝ} (hs : 0 < s) {X Y : operators E}
    (h : ∀ x y : Space V E,
      ⟪D.evolution V ((s : ℂ) * I) x, operator V X (operator V Y (D.evolution V ((s : ℂ) * I) y))⟫_ℂ =
        ⟪D.evolution V ((s : ℂ) * I) x,
          operator V X ((D.regular V).starProjection (operator V Y (D.evolution V ((s : ℂ) * I) y)))⟫_ℂ)
    (v : D.regular V) :
    (D.regular V).orthogonalProjectionOnto (operator V X (operator V Y v.val)) =
      D.compress V X (D.compress V Y v) :=
  D.project_on_regular_at V hs (R := operator V X * operator V Y)
    (S := operator V X * (D.regular V).starProjection * operator V Y) h v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Ultra.Flow
end
