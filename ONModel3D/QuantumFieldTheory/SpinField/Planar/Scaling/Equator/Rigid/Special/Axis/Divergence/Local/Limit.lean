module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Local.Hull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Local.Heat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Local.Rate
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Limits of Euclidean products at vanishing radius are local after real
smearing. The heat evolutions of the approximants only need a common
power bound, and convergence at each fixed positive time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Local

open Probe (Clock)
open Complex Filter Set Finset
open scoped Topology Nat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℂ → E →L[ℂ] E} {Ω : E} {S : ℕ → E →L[ℂ] E} {a : ℕ → ℝ} {A M : ℝ} {p : ℕ}

def Tempered (C : ℂ → E →L[ℂ] E) (M : ℝ) (p : ℕ) (x : E) : Prop :=
  ∀ r : ℝ, 0 < r → r ≤ 1 → ‖cool C r x‖ ≤ M * (r^p)⁻¹

private def level (p : ℕ) (x : E) (C : ℂ → E →L[ℂ] E) (i : ℕ) : ℝ :=
  ((1/2:ℝ)^(i+1))^(p+1) * ‖cool C ((1/2:ℝ)^(i+1)) x‖

omit [CompleteSpace E] in
private theorem level_bound {x : E} (h : Tempered C M p x) (i : ℕ) :
    ‖level p x C i‖ ≤ M * (1/2:ℝ)^(i+1) := by
  let r : ℝ := (1/2:ℝ)^(i+1)
  have hr : 0 < r := by positivity
  have hh := h r hr (pow_le_one₀ (by norm_num) (by norm_num))
  rw [Real.norm_of_nonneg (by unfold level; positivity)]
  calc
    _ ≤ r^(p+1) * (M * (r^p)⁻¹) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = M * r := by rw [pow_succ]; field_simp

private theorem geometric_tail (M : ℝ) : Summable fun i : ℕ => M * (1/2:ℝ)^(i+1) := by
  have h := (summable_geometric_two.mul_right (1/2:ℝ)).mul_left M
  exact h.congr fun i => by rw [pow_succ]

private theorem smeared_bound (hS : Smear C S a) (h : Clock C Ω) {x : E} (hx : Tempered C M p x)
    (j : ℕ) : ‖S j x‖ ≤ 2^(p+1) * a j * ‖cool C 1 x‖ +
      2^(p+1) * a (j+(p+1)) * ∑' i, level p x C i := by
  have hs : Summable (level p x C) := .of_norm_bounded (geometric_tail M) (level_bound hx)
  have h₁ := hs.hasSum.tendsto_sum_nat
  have h₂ : Tendsto (fun k : ℕ => ((1/2:ℝ)^k)^(p+1) * a (j+(p+1)) * ‖x‖) atTop (𝓝 0) := by
    have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).pow (p+1)
    rw [zero_pow p.succ_ne_zero] at hz
    simpa only [zero_mul] using (hz.mul_const (a (j+(p+1)))).mul_const ‖x‖
  have hl := ((h₁.const_mul (2^(p+1) * a (j+(p+1)))).const_add (2^(p+1) * a j * ‖cool C 1 x‖)).add h₂
  rw [add_zero] at hl
  exact ge_of_tendsto' hl fun k => heat_bound hS h (p+1) j k x

variable {ι : Type*} {l : Filter ι} {b : ι → ℝ} {δ : ι → E}

theorem lift_vanish (hS : Smear C S a) (h : Clock C Ω) (hA : 0 ≤ A) (ha : Gevrey a A)
    (hb : Tendsto b l (𝓝[>] 0)) (hu : ∀ᶠ i in l, Tempered C M p (δ i))
    (hz : ∀ r > (0:ℝ), Tendsto (fun i => cool C r (δ i)) l (𝓝 0)) :
    Tendsto (fun i => lift S (order (b i)) (b i) (δ i)) l (𝓝 0) := by
  obtain ⟨B₀,hB₀,h₀⟩ := polynomial_bound hA ha 0
  obtain ⟨B₁,hB₁,h₁⟩ := polynomial_bound hA ha (p+1)
  have hH : Tendsto (fun i => ∑' k, level p (δ i) C k) l (𝓝 0) := by
    rw [← tsum_zero (α := ℝ) (β := ℕ)]
    refine tendsto_tsum_of_dominated_convergence (geometric_tail M) (fun k => ?_)
      (hu.mono fun i hi k => level_bound hi k)
    have := ((hz ((1/2:ℝ)^(k+1)) (by positivity)).norm).const_mul (((1/2:ℝ)^(k+1))^(p+1))
    rw [norm_zero,mul_zero] at this
    exact this
  have h₂ : Tendsto (fun i => 2^(p+1) * B₀ * ‖cool C 1 (δ i)‖ +
      2^(p+1) * B₁ * ∑' k, level p (δ i) C k) l (𝓝 0) := by
    have := ((hz 1 one_pos).norm.const_mul (2^(p+1) * B₀)).add (hH.const_mul (2^(p+1) * B₁))
    simpa only [norm_zero,mul_zero,add_zero] using this
  refine squeeze_zero_norm' ?_ h₂
  filter_upwards [hu,hb.eventually h₀,hb.eventually h₁,hb.eventually self_mem_nhdsWithin]
    with i hi hp₀ hp₁ hpos
  have hpos' : 0 ≤ b i := le_of_lt hpos
  have hH₀ : 0 ≤ ∑' k, level p (δ i) C k := tsum_nonneg fun k => by unfold level; positivity
  have hterm (j : ℕ) : ‖((I*(b i:ℂ))^j / (j ! : ℂ)) • S j (δ i)‖ ≤
      2^(p+1) * ‖cool C 1 (δ i)‖ * ((b i)^j / j ! * a (j+0)) +
        2^(p+1) * (∑' k, level p (δ i) C k) * ((b i)^j / j ! * a (j+(p+1))) := by
    rw [norm_smul,norm_div,norm_pow,norm_mul,norm_I,one_mul,norm_real,Real.norm_of_nonneg hpos',
      Complex.norm_natCast,add_zero]
    refine (mul_le_mul_of_nonneg_left (smeared_bound hS h hi j) (by positivity)).trans_eq ?_
    ring
  rw [lift_apply,expand]
  refine (norm_sum_le_of_le _ fun j _ => hterm j).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  calc
    _ ≤ 2^(p+1) * ‖cool C 1 (δ i)‖ * B₀ + 2^(p+1) * (∑' k, level p (δ i) C k) * B₁ := by gcongr
    _ = _ := by ring

/-- The limit of the smeared approximants is annihilated by every real
map that annihilates the smeared self-adjoint local vectors. -/
theorem localize [l.NeBot] (hS : Smear C S a) (h : Clock C Ω) (hA : 0 ≤ A) (ha : Gevrey a A)
    {τ : ℝ} (hτ : 0 < τ) (hb : Tendsto b l (𝓝[>] 0))
    {T : Set (E →L[ℂ] E)} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (Φ : E →L[ℝ] F) (hΦ : ∀ x, ‖Φ x‖ ≤ ‖x‖)
    (hz : ∀ (k : ℕ) (B : Fin k → E →L[ℂ] E) (u : Fin k → ℝ) (c : ℂ), (∀ i, B i ∈ T) →
      (∀ i, |u i| ≤ τ) → Φ (S 0 ((c • placed C B u) Ω + star (c • placed C B u) Ω)) = 0)
    {K : ι → ℝ} {x : ι → E × E} {w : ι → E} {y : E}
    (hx : ∀ᶠ i in l, Dominated (products C Ω T (b i)) (K i) (x i))
    (hK : ∀ᶠ i in l, 0 ≤ K i)
    (hr : Tendsto (fun i => K i * Real.exp (-((b i)^(-(1/3:ℝ))))) l (𝓝 0))
    (hy : Tendsto (fun i => lift S (order (b i)) (b i) (w i)) l (𝓝 y))
    (hu₁ : ∀ᶠ i in l, Tempered C M p ((x i).1 - w i))
    (hz₁ : ∀ r > (0:ℝ), Tendsto (fun i => cool C r ((x i).1 - w i)) l (𝓝 0))
    (hu₂ : ∀ᶠ i in l, Tempered C M p ((x i).2 - w i))
    (hz₂ : ∀ r > (0:ℝ), Tendsto (fun i => cool C r ((x i).2 - w i)) l (𝓝 0)) : Φ y = 0 := by
  let D (i : ι) := lift S (order (b i)) (b i)
  have h₁ := lift_vanish hS h hA ha hb hu₁ hz₁
  have h₂ := lift_vanish hS h hA ha hb hu₂ hz₂
  have hlim : Tendsto (fun i => D i (x i).1 + D i (x i).2) l (𝓝 (y+y)) := by
    have hs := (h₁.add hy).add (h₂.add hy)
    rw [zero_add] at hs
    exact hs.congr fun i => by simp only [D,map_sub,sub_add_cancel]
  have herr : Tendsto (fun i => K i * error a (order (b i)) (b i) τ) l (𝓝 0) := by
    have hq := hr.const_mul (4 * Real.exp 1 * A)
    rw [mul_zero] at hq
    refine squeeze_zero' (hK.mp ((hb.eventually self_mem_nhdsWithin).mono fun i hp hk => ?_)) ?_ hq
    · have hp' : 0 ≤ b i := le_of_lt hp
      refine mul_nonneg hk ?_
      have hn := hS.nonneg
      unfold error
      exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by positivity) (hn _))
        (mul_nonneg (by positivity) (sum_nonneg fun j _ => mul_nonneg (by positivity) (hn j))))
    · filter_upwards [hK,hb.eventually (error_rate hA hτ ha)] with i hk he
      refine (mul_le_mul_of_nonneg_left he hk).trans_eq ?_
      ring
  have hzero : Tendsto (fun i => Φ (D i (x i).1 + D i (x i).2)) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ herr
    filter_upwards [hx,hb.eventually self_mem_nhdsWithin] with i hi hp
    exact pair_estimate h hS hp hτ Φ hΦ hz hi _
  have he := tendsto_nhds_unique ((Φ.continuous.tendsto _).comp hlim) hzero
  rw [map_add,← two_smul ℝ] at he
  exact (smul_eq_zero.mp he).resolve_left two_ne_zero

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Local
end
