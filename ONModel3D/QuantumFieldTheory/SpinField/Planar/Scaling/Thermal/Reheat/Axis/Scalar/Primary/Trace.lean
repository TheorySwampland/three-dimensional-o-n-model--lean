module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.PrimaryGram
import Mathlib.Tactic.Ring

/-! Pairing a scalar primary with the raised trace-free tensor
reduces the divergence identity to its squared norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open QFTInfra.CFT
open Stress.Insertion.Radial
open scoped InnerProductSpace

theorem zero_of_trace {G : ScalarStressKernel 2 (Fin 2)} {Δ r : ℝ} {x : Space G Δ}
    {T : Fin 3 → Fin 3 → Space G Δ} (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hx : Eigen G Δ 3 x) (hl : Lowest x) (hm : ∀ i j (f : Raw), ⟪x, M₀ G Δ i j f⟫_ℝ = 0)
    (ht : ∑ i, T i i = 0) (hr : Regular r)
    (hw : ∀ j, raised G Δ hr.radius j x = ∑ i, raised G Δ hr.radius i (T i j)) :
    x = 0 := by
  let u : Primary G Δ 3 := ⟨x, primary_mem.mpr ⟨hx, hl⟩⟩
  let c : ℝ := 6 * (r^(3:ℝ))^2
  have hc₀ : 0 < c :=
    mul_pos (by norm_num) (sq_pos_of_pos (Real.rpow_pos_of_pos hr.radius.1 _))
  have hu := transverse_bound hc hb
  have hgram (i j : Fin 3) (y : Space G Δ) :
      ⟪raised G Δ hr.radius i x, raised G Δ hr.radius j y⟫_ℝ =
        (if i = j then c else 0) * ⟪x, y⟫_ℝ := by
    refine (dense_lift G Δ).induction_on (p := fun y =>
      ⟪raised G Δ hr.radius i x, raised G Δ hr.radius j y⟫_ℝ =
        (if i = j then c else 0) * ⟪x, y⟫_ℝ)
      y (isClosed_eq (by fun_prop) (by fun_prop)) fun f => ?_
    rw [raised_lift hc hb hu hr]
    calc
      _ = r^(3:ℝ) * ((if i = j then 2 else 0) * 3 * ⟪x, lift G Δ (shrink Δ hr.radius f)⟫_ℝ -
        2 * ⟪x, M₀ G Δ i j (shrink Δ hr.radius f)⟫_ℝ) :=
        primary_gram_raw hc hb hr i j u (shrink Δ hr.radius f)
      _ = _ := by
        rw [hm, mul_zero, sub_zero, lift_shrink G Δ hr.radius, ← flow_lift hc hb hr.radius,
          ← flow_symm hc hb hr.radius, hx r hr.radius, real_inner_smul_left]
        by_cases h : i = j <;> simp only [h, ite_true, ite_false, c] <;> ring
  have hdiag (j : Fin 3) : ‖x‖^2 = ⟪x, T j j⟫_ℝ := by
    apply mul_left_cancel₀ hc₀.ne'
    have he := congrArg (fun y : Space G Δ => ⟪raised G Δ hr.radius j x, y⟫_ℝ) (hw j)
    change ⟪raised G Δ hr.radius j x, raised G Δ hr.radius j x⟫_ℝ =
      ⟪raised G Δ hr.radius j x, ∑ i, raised G Δ hr.radius i (T i j)⟫_ℝ at he
    rw [inner_sum] at he
    simp_rw [hgram] at he
    simpa [real_inner_self_eq_norm_sq, ite_mul] using he
  have hn : (3:ℝ) * ‖x‖^2 = 0 := by
    calc
      _ = ∑ j : Fin 3, ‖x‖^2 := by simp
      _ = ∑ j : Fin 3, ⟪x, T j j⟫_ℝ := Finset.sum_congr rfl fun j _ => hdiag j
      _ = 0 := by rw [← inner_sum, ht, inner_zero_right]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hn).resolve_left (by norm_num)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
