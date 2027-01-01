module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Difference.Criterion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Difference.Continue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Continuation of operator readings from an open interval using only real power-series control of vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Difference


open Set Filter Real
open Blend (Affine Prepared Price)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped InnerProductSpace fwdDiff Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω x y z : H} {F : H → ℝ} {P r t B : ℝ}
    {Y Z : H →L[ℂ] H} {n k : ℕ}

variable {X : ℝ → H} {f : ℝ → ℝ} {ε u : ℝ}

private theorem cost (he : 0 < ε) (hd : 0 ≤ B) (hd' : 32*B ≤ ε)
    (hp : 1 ≤ P) (ht : 0 < t) (ht' : 32768*P*t ≤ ε) (hn : 1 ≤ n) (hk : k ≤ 4*n) :
    2^k*B^n + 2^k*(4*P^n*(t^n*(2^k)^2)) ≤ ε^n := by
  have hp' := zero_lt_one.trans_le hp
  have hx : (2:ℝ)^k ≤ 16^n := by
    refine (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk).trans_eq ?_
    rw [pow_mul]; norm_num
  have h₁ : (2:ℝ)^k*B^n ≤ (ε/2)^n := by
    refine (mul_le_mul_of_nonneg_right hx (by positivity)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hd']) _
  have h₂ : (2:ℝ)^k*(4*P^n*(t^n*(2^k)^2)) ≤ (ε/2)^n := by
    calc
      _ ≤ (16:ℝ)^n*(4^n*P^n*(t^n*(16^n)^2)) := by
        gcongr
        simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hn
      _ = (16384*P*t)^n := by rw [← pow_mul,mul_comm n 2,pow_mul,← mul_pow,← mul_pow,← mul_pow,← mul_pow]; congr 1; ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith only [ht']) _
  refine (add_le_add h₁ h₂).trans ?_
  rw [← two_mul,div_pow,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn) (by positivity)

theorem Criterion.rapid (h : Criterion M Ω X f u) (hx : AnalyticAt ℝ X u) :
    Rapid f u := by
  intro ε he
  let B := min (ε/32) (1/2)
  have hB : B ∈ Ioo (0:ℝ) 1 := ⟨by unfold B; positivity,(min_le_right ..).trans_lt (by norm_num)⟩
  obtain ⟨P,hp,h⟩ := h B hB
  have hp' := zero_lt_one.trans_le hp
  let t := min (ε/(32768*P)) (1/2)
  have ht : t ∈ Ioo (0:ℝ) 1 := ⟨by unfold t; positivity,(min_le_right ..).trans_lt (by norm_num)⟩
  have ht' : t/2 ∈ Ioo (0:ℝ) 1 := ⟨half_pos ht.1,by linarith only [ht.2]⟩
  obtain ⟨U,hU,hu⟩ := h _ ht'
  obtain ⟨V,hV,hv⟩ := model hx ht'
  refine ⟨_,inter_mem hU hV,?_⟩
  filter_upwards [hu,hv,eventually_ge_atTop 1] with n hg hh hn a b hi k hk
  obtain ⟨F,r,hF,hc,hf⟩ := hg
  obtain ⟨Y,hY,hy⟩ := assemble ht (hh a b fun i h => (hi i h).2) hn
    (fun i h => hf _ (hi i h).1)
  refine (hY.estimate hF hc (by positivity) hk _ hy).trans (cost he hB.1.le ?_ hp ht.1 ?_ hn hk.2)
  · linarith only [show B ≤ ε/32 from min_le_left ..]
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity : 0 < 32768*P)).mp (min_le_left ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Difference
end
