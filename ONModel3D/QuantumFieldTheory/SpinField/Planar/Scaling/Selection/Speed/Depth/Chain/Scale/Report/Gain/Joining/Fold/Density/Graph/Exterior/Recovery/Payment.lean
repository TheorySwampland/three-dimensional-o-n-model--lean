module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Live
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A time-dependent matrix loses one small factor in the time discount and a second in the shell discount. Both losses are explicit before summation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery

open Network
open Shell (jump)

variable (out : Bool)
variable {P E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace P]
    {γ η ρ σ B C : ℝ} {k : ℕ} {c : ℕ → ℝ}

theorem shifted_time (hγ : 0 < γ) (hη : η ∈ Set.Ioc (0:ℝ) 1)
    (hρ : 0 < ρ) (hr : γ ≤ ρ*η) (t : ℤ) (k d j : ℕ) :
    weight γ t ≤ weight ρ t * ((η^k)⁻¹)^(j+d) * weight η (t+jump k out d j) := by
  rw [mul_assoc]
  have hp := cost hη.1 hη.2 le_rfl (pow_pos hη.1 k) t (jump k out d j)
    (j+d) (Shell.jump_size k out d j).le
  refine (pow_le_pow_left₀ hγ.le hr t.natAbs).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hp (weight_pos hρ t).le

theorem payment (hγ : 0 < γ) (hη : η ∈ Set.Ioc (0:ℝ) 1)
    (hρ : 0 < ρ) (hr : γ ≤ ρ*η) (hσ : 0 < σ) (hk : 1/2 < σ*η^k)
    (d : ℕ) (L : Table.Map P →L[ℝ] E →L[ℝ] E) (hc : ∀ j, |c j| ≤ (1/2:ℝ)^j)
    (t : ℤ) (j : ℕ) {A : Table.Map P} {u : ℤ → E}
    (ha : Line.fee ρ σ t j * ‖A‖ ≤ C) (hu : Rated η u B) :
    weight γ t * ‖(c j • L A) (u (t+jump k out d j))‖ ≤
      costRow η k d L * rate η σ k ^ j * C * B := by
  let m := jump k out d j
  have he := hη.1
  have h₁ := weight_pos hρ t
  have h₂ := weight_pos he (t+m)
  have h₃ := (rate_lt hk).1
  have h₄ : 0 ≤ costRow η k d L := by unfold costRow; positivity
  have h₅ : 0 ≤ C := (mul_nonneg (mul_nonneg h₁.le (pow_pos hσ j).le)
    (norm_nonneg _)).trans ha
  rw [_root_.smul_apply,norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul (shifted_time out hγ hη hρ hr t k d j)
    (mul_le_mul (hc j) (L.le_opNorm₂ A (u (t+m))) (norm_nonneg _) (by positivity))
    (mul_nonneg (abs_nonneg _) (norm_nonneg _))
    ((weight_pos hγ t).le.trans (shifted_time out hγ hη hρ hr t k d j))).trans ?_
  refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_left ha
    (mul_nonneg h₄ (pow_pos h₃ j).le)) (hu (t+m))
    (mul_nonneg h₂.le (norm_nonneg _)) (by positivity))
  apply le_of_eq
  rw [rate,costRow,div_eq_mul_inv (1/2:ℝ) (σ*η^k),mul_inv,mul_pow,mul_pow,
    Line.fee,← show weight ρ t = ρ^t.natAbs from rfl,pow_add]
  have h₆ : (σ⁻¹)^j * σ^j = 1 := by rw [← mul_pow,inv_mul_cancel₀ hσ.ne',one_pow]
  conv_lhs => rw [← show (σ⁻¹)^j * σ^j * weight ρ t = weight ρ t by rw [h₆,one_mul]]
  rw [← inv_pow (η^k) d]
  unfold m
  ring

theorem partial_cost (hγ : 0 < γ) (hη : η ∈ Set.Ioc (0:ℝ) 1)
    (hρ : 0 < ρ) (hr : γ ≤ ρ*η) (hσ : 0 < σ) (hk : 1/2 < σ*η^k)
    (d : ℕ) (L : Table.Map P →L[ℝ] E →L[ℝ] E) (hc : ∀ j, |c j| ≤ (1/2:ℝ)^j)
    (t : ℤ) (J : ℕ) {a : ℕ → Table.Map P} {u : ℤ → E}
    (hC : 0 ≤ C) (ha : ∀ j < J, Line.fee ρ σ t j * ‖a j‖ ≤ C) (hu : Rated η u B) :
    weight γ t * ‖∑ j ∈ Finset.range J, (c j • L (a j)) (u (t+jump k out d j))‖ ≤
      costRow η k d L * (1-rate η σ k)⁻¹ * C * B := by
  have hh := rate_lt hk
  have hn := hη.1
  have hK : 0 ≤ costRow η k d L := by unfold costRow; positivity
  have hB := (mul_nonneg (weight_pos hη.1 _).le (norm_nonneg _)).trans (hu t)
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (weight_pos hγ t).le).trans ?_
  rw [Finset.mul_sum]
  have hq := hasSum_geometric_of_lt_one hh.1.le hh.2
  have hs := sum_le_hasSum (Finset.range J) (fun j _ => pow_nonneg hh.1.le j) hq
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hK) hC) hB)
  rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
  exact Finset.sum_le_sum fun j hj => payment out hγ hη hρ hr hσ hk d L hc t j
    (ha j (Finset.mem_range.mp hj)) hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery
end
