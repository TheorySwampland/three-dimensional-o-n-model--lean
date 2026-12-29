module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Sum.Line
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.NormNum

/-! A product of two summable line profiles controls the plane profile in the maximum norm. The line estimate also handles the second weighted moment in the transverse direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane

theorem plane_sum {p : ℝ} (hp : 2 < p) :
    ∃ C ≥ (0:ℝ), ∀ t : ℝ, 1 ≤ t →
      Summable (fun y : Fin 2 → ℤ => (t+‖y‖)^(-p)) ∧
      (∑' y : Fin 2 → ℤ, (t+‖y‖)^(-p)) ≤ C * t^(2-p) := by
  obtain ⟨C,hC,hline⟩ := line_sum (q := p/2) (by linarith)
  refine ⟨C^2,sq_nonneg _,fun t ht => ?_⟩
  have ht' : 0 < t := zero_lt_one.trans_le ht
  let f := fun j : ℤ => (t+‖j‖)^(-(p/2))
  let g := fun z : ℤ × ℤ => f z.1 * f z.2
  obtain ⟨hf,hb⟩ := hline t ht
  have hn : 0 ≤ f := fun _ => Real.rpow_nonneg (by positivity) _
  have hg : Summable g := hf.mul_of_nonneg hf hn hn
  let e := finTwoArrowEquiv ℤ
  have hs : Summable (g ∘ e) := e.summable_iff.mpr hg
  have he (y : Fin 2 → ℤ) : (t+‖y‖)^(-p) ≤ (g ∘ e) y := by
    let a := (t+‖y‖)^(-(p/2))
    have hl (i : Fin 2) : a ≤ f (y i) :=
      Real.rpow_le_rpow_of_nonpos (by positivity)
        (add_le_add_right (norm_le_pi_norm y i) t) (by linarith)
    have ha : 0 ≤ a := Real.rpow_nonneg (by positivity) _
    have heq : (t+‖y‖)^(-p) = a*a := by
      unfold a
      rw [← Real.rpow_add (by positivity),show -(p/2)+ -(p/2) = -p by ring]
    exact heq.trans_le (mul_le_mul (hl 0) (hl 1) ha (hn _))
  have hi := Summable.of_nonneg_of_le (fun _ => Real.rpow_nonneg (by positivity) _) he hs
  refine ⟨hi,(hi.tsum_le_tsum he hs).trans ?_⟩
  refine ((e.tsum_eq g).trans (hf.tsum_mul_tsum hf hg).symm).trans_le ?_
  refine (mul_self_le_mul_self (tsum_nonneg hn) hb).trans_eq ?_
  rw [mul_mul_mul_comm,← sq,← Real.rpow_add ht',show 1-p/2+(1-p/2) = 2-p by ring]

theorem moment_sum : Summable (fun m : ℤ => (m:ℝ)^2 * (1+‖m‖)^(-(4:ℝ))) := by
  obtain ⟨_,_,h⟩ := line_sum (q := 2) (by norm_num)
  refine Summable.of_nonneg_of_le (fun m => by positivity) ?_ (h 1 le_rfl).1
  intro m
  have hm : (m:ℝ)^2 ≤ (1+‖m‖)^2 := by
    rw [← sq_abs,← Real.norm_eq_abs,Int.norm_cast_real]
    exact pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) _
  refine (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (1+‖m‖)^(-(4:ℝ)))).trans_eq ?_
  rw [← Real.rpow_natCast _ 2,← Real.rpow_add (by positivity)]
  norm_num

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane
end
