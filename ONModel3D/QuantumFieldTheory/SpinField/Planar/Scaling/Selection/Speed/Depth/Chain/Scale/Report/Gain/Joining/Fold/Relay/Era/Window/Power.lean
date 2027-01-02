module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Spend one extra power to discard a fixed constant in any uniform error, and choose the arm count before fixing the measurement depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Window

open Filter Asymptotics Finset Network Meet Selection.Path
open Real (exp log)
open scoped Topology

variable {l : Filter ℕ} {w J : ℕ → ℝ} {b D M d k : ℕ} {ρ σ : ℝ}

theorem absorb {I E : Type} [NormedAddCommGroup E] {g : Filter I} {v : I → ℝ} {f : I → E}
    (hv : PositiveScale g v) (h : f =O[g] fun z => v z ^ (M+1)) :
    ∀ᶠ z in g, ‖f z‖ ≤ v z ^ M := by
  obtain ⟨C,_,hC⟩ := h.exists_pos
  filter_upwards [hv.pos,hC.bound,Actual.Residual.absorb_nat hv (Nat.lt_succ_self M) C]
    with z hz hu he
  rw [Real.norm_of_nonneg (pow_nonneg hz.le _)] at hu
  exact hu.trans he

theorem decay (hw : PositiveScale l w) {c : ℝ} (hc : 0 < c) (M : ℕ) :
    ∀ᶠ b in atTop, ∀ᶠ s in l, exp (-c*depth w b s) ≤ w s^M := by
  filter_upwards [hw.decay hc (lower_depth w) (M+1)] with b hb
  filter_upwards [absorb hw hb] with s hs
  rwa [Real.norm_of_nonneg (Real.exp_pos _).le] at hs

theorem geometric (hw : PositiveScale l w) (hρ : 0 < ρ) (hr : ρ < 1) (M : ℕ) :
    ∀ᶠ b in atTop, ∀ᶠ s in l, ρ^(2*depth w b s) ≤ w s^M := by
  filter_upwards [decay hw (neg_pos.mpr (Real.log_neg hρ hr)) M] with b hb
  filter_upwards [hb] with s hs
  rw [neg_neg,mul_comm,Real.exp_natCast_mul,Real.exp_log hρ] at hs
  exact (pow_le_pow_of_le_one hρ.le hr.le (show depth w b s ≤ 2*depth w b s by omega)).trans hs

theorem rate (hw : PositiveScale l w) (D : ℕ) :
    ∃ σ ∈ Set.Ioo (0:ℝ) 1, ∀ᶠ s in l, exp (4*σ*depth w D s) * w s ≤ exp 1 := by
  obtain ⟨ε,hε,he⟩ := Lag.price_log hw D
  let σ := min (1/2) (ε/4)
  have hσ : 0 < σ := by unfold σ; positivity
  have hx : 4*σ ≤ ε := by linarith only [show σ ≤ ε/4 from min_le_right ..]
  refine ⟨σ,⟨hσ,(min_le_left ..).trans_lt (by norm_num)⟩,?_⟩
  filter_upwards [he,hw.pos] with s hs hp
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg _))) hp.le).trans (hs _ le_rfl)

theorem spend {w A C : ℝ} (hw : 0 ≤ w) (hA : 0 ≤ A) (hC : 0 ≤ C) (h : A*w ≤ exp 1) (M : ℕ) :
    C*A^2*w^(M+2) ≤ C*exp 1^2*w^M := by
  have hh := pow_le_pow_left₀ (mul_nonneg hA hw) h 2
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hC)
    (pow_nonneg hw M))
  rw [pow_add]
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Window
end
