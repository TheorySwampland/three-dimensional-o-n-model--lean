module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Metric
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! All positive orders of the length derivative, tested at the
scale of a moving patch, have bounded sup and spatial Lipschitz
costs. The constants are independent of the curvature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Profile

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point radius)
open Source.Motion
open Source.Gate (Data mark parameters ratio coeff polynomial denom depth depth_pos
  safe safe_eq safe_pos fixed factor factor_pos)
open scoped ContDiff Topology

variable {t s u A B : ℝ} {x y z v p : Point 2}

def field (t s u A : ℝ) (x y v : Point 2) :=
  lengthLog t s (x+A • v) u y

theorem derivative (t : ℝ) (hs : 0 < s) (u A : ℝ) (x y v : Point 2)
    {j : ℕ} (hj : 0 < j) :
    iteratedFDeriv ℝ j (field t s u A x y) v =
      iteratedFDeriv ℝ j (delta (parameter t s u A (x+A • v) y)) 0 := by
  let f := field t s u A x y
  have he : delta (parameter t s u A (x+A • v) y) =ᶠ[𝓝 0] fun w => f (v+w)-f v := by
    simp only [f,field,smul_add,← add_assoc x]
    exact delta_germ t hs u A _ _
  rw [(he.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds]
  have hh : iteratedFDeriv ℝ j (fun w => f (v+w)-f v) 0 =
      iteratedFDeriv ℝ j (fun w => f (v+w)) 0 := by
    cases j with
    | zero => omega
    | succ k =>
      simp only [iteratedFDeriv_succ_eq_comp_right,fderiv_sub_const]
  rw [hh,iteratedFDeriv_comp_add_left,add_zero]

theorem ratio_le (t : ℝ) (hs : 0 < s) (u : ℝ) (x : Point 2) :
    ratio t s u x * Source.Gate.scale t s u x ≤ 1 := by
  have h := Source.Gate.width_pos hs
  have ht := U_pos hs.le x u
  rw [ratio,Source.Gate.scale,show
    √s * (exp t * U s x u)⁻¹ * (exp t * Source.Gate.width s * U s x u) =
      Source.Gate.width s * √s by field_simp,← le_div_iff₀ (sqrt_pos.mpr hs),one_div]
  exact min_le_right ..

set_option maxHeartbeats 800000 in
theorem controls (N : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ {P B}, Patch P B → B = Source.Gate.scale P.t P.s P.u P.center →
      ∀ v : Point 2, ‖v‖ ≤ 1 → ∀ j : ℕ, 0 < j → j ≤ N → ∀ V : Fin j → Point 2,
      (∀ i, ‖V i‖ ≤ 1) →
      let d := fun y => iteratedFDeriv ℝ j (field P.t P.s P.u P.side P.center y) v V
      (∀ y, |d y| ≤ C) ∧ ∀ y z, |d y-d z| ≤ C*(dist y z/B) := by
  obtain ⟨C,hC,h⟩ := Source.Gate.uniform delta_regular (R := 16) (by norm_num) N
  have hp := zero_lt_one.trans_le hC
  refine ⟨6*C,by linarith only [hC],?_⟩
  intro P B e hs v hv j hj hn V hV d
  let p := parameter P.t P.s P.u P.side (P.source v)
  have hm (y) : ‖p y‖ ≤ 16 := by
    refine max_le (Source.Gate.fixed_norm e.curve.le e.time.1 e.positive
      (e.angle hv) (e.u_bound hs)) ?_
    exact (Source.Gate.norm_parameters _ _ (le_refl (0:ℝ))).trans (by norm_num)
  have he (y) : d y = iteratedFDeriv ℝ j (delta (p y)) 0 V := by
    unfold d
    rw [derivative _ e.curve _ _ _ _ _ hj]
    rfl
  constructor
  · intro y
    rw [he]
    exact (h j hn _ (hm y) V hV).1.trans (by linarith only [hp])
  intro y z
  rw [he,he]
  have hr := Source.Gate.ratio_pos P.t e.curve P.u (P.source v)
  have h₁ : ratio P.t P.s P.u (P.source v)*B ≤ 2 := by
    rw [hs]
    linarith only [mul_le_mul_of_nonneg_left (e.scale_le hv) hr.le,
      ratio_le P.t e.curve P.u (P.source v)]
  refine ((h j hn _ (hm y) V hV).2 _ (hm z)).trans
    ((mul_le_mul_of_nonneg_left (parameter_dist _ e.curve _ _ _ y z) hp.le).trans ?_)
  rw [← mul_div_assoc,le_div_iff₀ e.unit]
  linarith only [mul_le_mul_of_nonneg_left h₁ (mul_nonneg hp.le (dist_nonneg (x := y) (y := z)))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Profile
end
