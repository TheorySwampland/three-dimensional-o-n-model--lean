module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Local.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Local.Taylor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Local.Chain
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! A Euclidean product and its reflected adjoint, after smearing in real
time, are close to a self-adjoint local vector. The error is uniform in
the number of factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Local

open Probe (Clock increments)
open Finset MeasureTheory Complex
open scoped ComplexConjugate Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℂ → E →L[ℂ] E} {Ω : E} {S : ℕ → E →L[ℂ] E} {a : ℕ → ℝ} {k : ℕ}
    {B : Fin k → E →L[ℂ] E} {s : Fin k → ℝ} {b τ : ℝ}

def error (a : ℕ → ℝ) (n : ℕ) (b τ : ℝ) : ℝ :=
  2 * Real.exp 1 * (((n+1:ℕ)*b)^(n+1) / n.factorial * a (n+1) +
    ((n+1:ℕ)*b/τ)^(n+1) * ∑ j ∈ range (n+1), τ^j / j.factorial * a j)

/-- The smeared reading along the ray, with the time shift continued. -/
def along (C : ℂ → E →L[ℂ] E) (Ω : E) (S : ℕ → E →L[ℂ] E) (B : Fin k → E →L[ℂ] E)
    (s : Fin k → ℝ) (b : ℝ) (n : ℕ) (z : ℂ) : E :=
  expand S (n+1) (z*b) (ray C Ω B s z)

private theorem along_decays (h : Clock C Ω) (hS : Smear C S a) (hb : 0 < b)
    (hB : ∀ i, ‖B i‖ ≤ 1) (hs : ∀ i, 0 < increments s i) (n : ℕ) :
    Decays fun z => weight (n+1) z • along C Ω S B s b n z := by
  refine weighted_decays (m := n) (A := ∑ j ∈ range (n+1), b^j / j.factorial * a j) n.lt_succ_self
    ?_ ?_ ?_
  · unfold along expand
    refine DifferentiableOn.fun_sum fun j _ => ?_
    exact DifferentiableOn.smul (by fun_prop)
      ((S j).differentiable.comp_differentiableOn (ray_differentiable h B hs))
  · unfold along expand
    refine continuousOn_finsetSum _ fun j _ => ?_
    exact ContinuousOn.smul (by fun_prop) ((S j).continuous.comp_continuousOn (ray_continuous h B hs))
  intro z hz
  refine (hS.expand_bound (n+1) _ _).trans ((mul_le_of_le_one_right
    (sum_nonneg fun j _ => mul_nonneg (by positivity) (hS.nonneg j)) (ray_bound h hB hs hz)).trans ?_)
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  have hj' : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hp : ‖z‖^j ≤ (1+‖z‖)^n :=
    (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) j).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) hj')
  have ha := hS.nonneg j
  rw [norm_mul,norm_real,Real.norm_of_nonneg hb.le,mul_pow]
  calc
    _ = b^j / j.factorial * a j * ‖z‖^j := by ring
    _ ≤ _ := by gcongr

private theorem near (h : Clock C Ω) (hS : Smear C S a) (hb : 0 < b)
    (hB : ∀ i, ‖B i‖ ≤ 1) (n : ℕ) (y : ℝ) :
    ‖weight (n+1) y • along C Ω S B s b n y -
      weight (n+1) y • S 0 (placed C B (fun i => y * (s i - b)) Ω)‖ ≤
        Real.exp 1 * (((n+1:ℕ)*b)^(n+1) / n.factorial * a (n+1)) := by
  let x := placed C B (fun i => y * (s i - b)) Ω
  have hx : ‖x‖ ≤ 1 := ((placed C B _).le_of_opNorm_le (placed_bound h hB _) Ω).trans_eq
    (by rw [h.unit,mul_one])
  have ht := hS.taylor h n x (y*b)
  have he : along C Ω S B s b n y = expand S (n+1) ((y*b : ℝ) : ℂ) (C ((y*b : ℝ) : ℂ) x) := by
    rw [along,ray_real h B s b y,ofReal_mul]
  have hw := weight_pays (n+1) (z := (y:ℂ)) (by simp)
  rw [norm_real,Real.norm_eq_abs] at hw
  have ha := hS.nonneg (n+1)
  rw [← smul_sub,norm_smul,he]
  calc
    _ ≤ ‖weight (n+1) (y:ℂ)‖ * (|y*b|^(n+1) / n.factorial * a (n+1) * ‖x‖) := by gcongr
    _ ≤ ‖weight (n+1) (y:ℂ)‖ * (|y*b|^(n+1) / n.factorial * a (n+1) * 1) := by gcongr
    _ = (‖weight (n+1) (y:ℂ)‖ * |y|^(n+1)) * (b^(n+1) / n.factorial * a (n+1)) := by
      rw [abs_mul,abs_of_pos hb,mul_pow]
      ring
    _ ≤ (Real.exp 1 * ((n+1:ℕ):ℝ)^(n+1)) * (b^(n+1) / n.factorial * a (n+1)) := by gcongr
    _ = _ := by rw [mul_pow]; ring

private theorem far (h : Clock C Ω) (hS : Smear C S a) (hb : 0 < b) (hτ : 0 < τ)
    (hB : ∀ i, ‖B i‖ ≤ 1) (hs : ∀ i, 0 < increments s i) (n : ℕ) {y : ℝ} (hy : τ < |y| * b) :
    ‖weight (n+1) y • along C Ω S B s b n y‖ ≤
      Real.exp 1 * (((n+1:ℕ)*b/τ)^(n+1) * ∑ j ∈ range (n+1), τ^j / j.factorial * a j) := by
  have hp : 0 < |y| := pos_of_mul_pos_left (hτ.trans hy) hb.le
  have hw := weight_pays (n+1) (z := (y:ℂ)) (by simp)
  rw [norm_real,Real.norm_eq_abs,← le_div_iff₀ (by positivity)] at hw
  have hg := (hS.expand_bound (n+1) ((y:ℂ)*b) (ray C Ω B s y)).trans (mul_le_of_le_one_right
    (sum_nonneg fun j _ => mul_nonneg (by positivity) (hS.nonneg j))
    (ray_bound h hB hs (by simp)))
  rw [norm_smul]
  refine (mul_le_mul hw hg (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_sum,mul_sum,mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hj' : j ≤ n+1 := (mem_range.mp hj).le
  have ha := hS.nonneg j
  have hq : b^j * |y|^j * τ^(n+1) ≤ b^(n+1) * |y|^(n+1) * τ^j := by
    have h₁ : τ^(n+1-j) ≤ (|y| * b)^(n+1-j) := pow_le_pow_left₀ hτ.le hy.le _
    calc
      _ = b^j * |y|^j * τ^j * τ^(n+1-j) := by rw [mul_assoc (b^j * |y|^j),← pow_add,Nat.add_sub_cancel' hj']
      _ ≤ b^j * |y|^j * τ^j * (|y| * b)^(n+1-j) := by gcongr
      _ = (b^j * b^(n+1-j)) * (|y|^j * |y|^(n+1-j)) * τ^j := by rw [mul_pow]; ring
      _ = _ := by rw [← pow_add,← pow_add,Nat.add_sub_cancel' hj']
  rw [norm_mul,norm_real,norm_real,Real.norm_eq_abs,Real.norm_of_nonneg hb.le,mul_pow,div_pow,mul_pow]
  have h₂ : |y|^j * b^j / |y|^(n+1) ≤ b^(n+1) / τ^(n+1) * τ^j := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hq]
  calc
    _ = Real.exp 1 * ((n+1:ℕ):ℝ)^(n+1) * (a j / j.factorial) * (|y|^j * b^j / |y|^(n+1)) := by ring
    _ ≤ Real.exp 1 * ((n+1:ℕ):ℝ)^(n+1) * (a j / j.factorial) * (b^(n+1) / τ^(n+1) * τ^j) := by
      gcongr
    _ = _ := by ring

theorem product_estimate (h : Clock C Ω) (hS : Smear C S a) (hb : 0 < b) (hτ : 0 < τ)
    (hB : ∀ i, ‖B i‖ ≤ 1) (hs : ∀ i, 0 < increments s i)
    (hs' : ∀ i, 0 < increments (fun i => 2*b - s i.rev) i)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (Φ : E →L[ℝ] F)
    (hΦ : ∀ x, ‖Φ x‖ ≤ ‖x‖)
    (hz : ∀ (y : ℝ) (c : ℂ), |y| * b ≤ τ → let A := c • placed C B (fun i => y * (s i - b))
      Φ (S 0 (A Ω + star A Ω)) = 0) (n : ℕ) :
    ‖Φ (along C Ω S B s b n I +
      along C Ω S (fun i => star (B i.rev)) (fun i => 2*b - s i.rev) b n I)‖ ≤ error a n b τ := by
  let B' (i : Fin k) := star (B i.rev)
  let s' (i : Fin k) := 2*b - s i.rev
  let F₁ (z : ℂ) := weight (n+1) z • along C Ω S B s b n z
  let F₂ (z : ℂ) := weight (n+1) z • along C Ω S B' s' b n z
  have hB' (i) : ‖B' i‖ ≤ 1 := by
    simp only [B',norm_star]
    exact hB _
  have h₁ : Decays F₁ := along_decays h hS hb hB hs n
  have h₂ : Decays F₂ := along_decays h hS hb hB' hs' n
  have hF₁ : F₁ I = along C Ω S B s b n I := by simp only [F₁,weight_one,one_smul]
  have hF₂ : F₂ I = along C Ω S B' s' b n I := by simp only [F₂,weight_one,one_smul]
  have hflip : (∫ θ in Set.Ioc 0 (2*π), F₂ (height θ)) = ∫ θ in Set.Ioc 0 (2*π), F₂ (-height θ : ℝ) := by
    rw [← intervalIntegral.integral_of_le (by positivity),← intervalIntegral.integral_of_le (by positivity)]
    have hh := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2*π)
      (fun θ => F₂ (height θ)) (2*π)
    rw [sub_self,sub_zero] at hh
    rw [← hh]
    exact intervalIntegral.integral_congr fun θ _ => by simp only [height_reflect]
  have hi₂ : Integrable (fun θ => F₂ (-height θ : ℝ)) (volume.restrict (Set.Ioc 0 (2*π))) := by
    have hh := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mpr h₂.integrable
    have hr := hh.comp_sub_left (2*π)
    rw [sub_zero,sub_self] at hr
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp hr.symm).congr
      (.of_forall fun θ => by simp only [height_reflect])
  have hpoint (y : ℝ) : ‖Φ (F₁ y + F₂ (-y : ℝ))‖ ≤ error a n b τ := by
    rcases le_or_gt (|y| * b) τ with hy | hy
    · let A := weight (n+1) y • placed C B (fun i => y * (s i - b))
      have hA : star A = weight (n+1) (-y : ℝ) • placed C B' (fun i => -y * (s' i - b)) := by
        change star (weight (n+1) (y:ℂ) • placed C B _) = _
        rw [star_smul,placed_star h]
        congr 1
        · exact weight_conj (n+1) y
        · congr 1
          funext i
          simp only [s']
          ring
      have hn₁ := near (s := s) h hS hb hB n y
      have hn₂ := near (s := s') h hS hb hB' n (-y)
      have hzero := hz y (weight (n+1) y) hy
      dsimp only at hzero
      change Φ (S 0 (A Ω + star A Ω)) = 0 at hzero
      have he : S 0 (A Ω + star A Ω) = weight (n+1) y • S 0 (placed C B (fun i => y * (s i - b)) Ω) +
          weight (n+1) (-y : ℝ) • S 0 (placed C B' (fun i => -y * (s' i - b)) Ω) := by
        rw [hA,map_add]
        simp only [A,smul_apply,map_smul]
      rw [← sub_zero (Φ _),← hzero,← map_sub,he,add_sub_add_comm]
      refine (hΦ _).trans ((norm_add_le _ _).trans ((add_le_add hn₁ hn₂).trans ?_))
      have ha (j : ℕ) := hS.nonneg j
      rw [error,← two_mul,mul_assoc 2]
      gcongr
      refine le_add_of_nonneg_right (mul_nonneg (by positivity) (sum_nonneg fun j _ =>
        mul_nonneg (by positivity) (ha j)))
    have hf₁ := far h hS hb hτ hB hs n hy
    have hf₂ := far h hS hb hτ hB' hs' n (y := -y) (by rwa [abs_neg])
    refine (hΦ _).trans ((norm_add_le _ _).trans ((add_le_add hf₁ hf₂).trans ?_))
    have ha := hS.nonneg (n+1)
    rw [error,← two_mul,mul_assoc 2]
    gcongr
    exact le_add_of_nonneg_left (by positivity)
  rw [← hF₁,← hF₂,h₁.evaluate,h₂.evaluate,hflip,← smul_add,← integral_add h₁.integrable hi₂]
  have hi : Integrable (fun θ => F₁ (height θ) + F₂ (-height θ : ℝ))
      (volume.restrict (Set.Ioc 0 (2*π))) := h₁.integrable.add hi₂
  rw [map_smul,← Φ.integral_comp_comm hi,norm_smul,
    Real.norm_of_nonneg (by positivity)]
  have hb' := norm_integral_le_of_norm_le_const (μ := volume.restrict (Set.Ioc 0 (2*π)))
    (.of_forall fun θ => hpoint (height θ))
  rw [Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,
    ENNReal.toReal_ofReal (by positivity)] at hb'
  calc
    _ ≤ (2*π)⁻¹ * (error a n b τ * (2*π)) := by gcongr
    _ = _ := by field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Local
end
