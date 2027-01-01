module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Interpolation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! An analytic projected path and a local fourth moment bound
suffice for rapid differences of the diagonal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward

open Set Filter
open scoped Topology fwdDiff

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {S : Submodule ℝ E} {L : E →ₗ[ℝ] H} {B : E → E → ℝ} {C D t : ℝ}
    {n k : ℕ} {x : ℕ → E}

namespace Interpolated

private theorem cost {ε : ℝ} (hD : 1 ≤ D) (ht : 0 < t)
    (ht' : 256*t*D^2 ≤ ε) (hn : 1 ≤ n) (hk : k ≤ 4*n) :
    (2:ℝ)^k * (2^k * t^n * D^2) ≤ ε^n := by
  have hx : (2:ℝ)^k ≤ 16^n := by
    refine (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk).trans_eq ?_
    rw [pow_mul]; norm_num
  have hy : D^2 ≤ (D^2)^n := by
    simpa only [pow_one] using pow_le_pow_right₀ (one_le_pow₀ hD (n := 2)) hn
  calc
    _ ≤ (16:ℝ)^n * (16^n * t^n * (D^2)^n) := by gcongr
    _ = (256*t*D^2)^n := by rw [← mul_pow,← mul_pow,← mul_pow]; congr 1; ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) ht' _

theorem rapid (h : Interpolated S L B C) {X : ℝ → E} {f : ℝ → ℝ} {u : ℝ}
    (hx : AnalyticAt ℝ (fun a => L (X a)) u)
    (he : ∀ᶠ a in 𝓝 u, X a ∈ S ∧ ‖X a‖ ≤ D ∧ f a = B (X a) (X a)) :
    Difference.Rapid f u := by
  intro ε hε
  let P := max 1 (max C D)
  have hp : 1 ≤ P := le_max_left ..
  have hc : C ≤ P := (le_max_left ..).trans (le_max_right ..)
  have hd : D ≤ P := (le_max_right ..).trans (le_max_right ..)
  have hp' := zero_lt_one.trans_le hp
  let t := min (ε/P^2/256) (1/2)
  have ht : t ∈ Ioo (0:ℝ) 1 := ⟨by unfold t; positivity,(min_le_right ..).trans_lt (by norm_num)⟩
  have ht' : t^2 ∈ Ioo (0:ℝ) 1 :=
    ⟨pow_pos ht.1 2,pow_lt_one₀ ht.1.le ht.2 (by decide)⟩
  have hw : 256*t*P^2 ≤ ε := by
    rw [← le_div_iff₀ (by positivity : 0 < P^2),mul_comm]
    exact (le_div_iff₀ (by norm_num : (0:ℝ) < 256)).mp (min_le_left ..)
  obtain ⟨U,hU,hg⟩ := Difference.model hx ht'
  refine ⟨_,inter_mem hU he,?_⟩
  filter_upwards [hg,eventually_ge_atTop 1] with n hy hn a b hi k hk
  obtain ⟨z,hz,he'⟩ := hy a b (fun i h => (hi i h).1)
  let Y (i : ℕ) := X (a + (min i (4*n):ℕ) * b)
  have hY (i : ℕ) : Y i ∈ S ∧ ‖Y i‖ ≤ P :=
    ⟨(hi _ (min_le_right i (4*n))).2.1,((hi _ (min_le_right i (4*n))).2.2.1).trans hd⟩
  have eq (i : ℕ) (h : i ≤ 4*n) : Y i = X (a+(i:ℝ)*b) := by simp only [Y,min_eq_left h]
  have e := h.estimate hp hc ht.1 (fun i => (hY i).1) (fun i => (hY i).2)
    hz (fun i h => by rw [eq _ h]; exact he' i h) hk
  have err := Difference.error (Difference.line f a b) (fun i => B (Y i) (Y i)) 0 k
    (B := 0) (fun i hi' => by
      have hl : i ≤ 4*n := hi'.2.trans (by simpa using hk.2)
      rw [Difference.line,eq _ hl,(hi i hl).2.2.2,sub_self,norm_zero])
  rw [mul_zero] at err
  rw [sub_eq_zero.mp (norm_le_zero_iff.mp err)]
  exact e.trans (cost hp ht.1 hw hn hk.2)

end Interpolated

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward
end
