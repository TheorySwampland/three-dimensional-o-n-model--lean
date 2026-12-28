module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction.Diameter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction.Embed

/-! Root factors for an induction at the group diameter D. The same
coarse multiplicative comparison covers cross-block diameters, active
prediction radii and microscopic singleton bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction

open Cumulant Forest Finset MeasureTheory Prediction
open StatisticalMechanics.PhaseDiagram (LatticeBond)

variable {I : Type} [DecidableEq I] {R k : ℕ} {D d α η a C Y : ℝ}
  {A : Finset I} {x : I → LatticeBond} {t : Cumulant.Tree I}

def fee (k : ℕ) (η a C : ℝ) : ℝ :=
  C * mark 1 a (scale k (η/2))

theorem fee_pos (k : ℕ) (η a : ℝ) (hC : 0 < C) : 0 < fee k η a C :=
  mul_pos hC (Real.exp_pos _)

def payment (R : ℕ) (a D C : ℝ) (x : I → LatticeBond) (t : Cumulant.Tree I)
    (A : Finset I) : ℝ :=
  C^A.card * branch R a x (fun _ => D) t A

theorem pay (hR : 0 < R) (hk : 0 < k) (hη : 0 < η) (ha : 0 ≤ a)
    (hC : 0 ≤ C) (hd : 0 < D) (hs : scale k (η/2) * D ≤ d) (ht : t.Fits A)
    (h : Y ≤ C^A.card * t.product R a x A * mark R a d) :
    Y ≤ payment R a D (fee k η a C) x t A := by
  have hm := mark_transfer hR ha (scale_pos hk (half_pos hη)) hd hs
  have hp : 1 ≤ mark 1 a (scale k (η/2)) :=
    Real.one_le_exp_iff.mpr (mul_nonneg ha (height_nonneg ..))
  have hle : mark 1 a (scale k (η/2)) ≤ mark 1 a (scale k (η/2)) ^ A.card :=
    le_self_pow₀ hp (card_pos.mpr ⟨t.root,ht.1⟩).ne'
  have hz : 0 ≤ t.product R a x A := (Real.exp_pos _).le
  refine h.trans ((mul_le_mul_of_nonneg_left
    (hm.trans (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le)) (by positivity)).trans_eq ?_)
  rw [payment,fee,mul_pow,branch]
  ring

theorem half_scale (hk : 0 < k) (hη : 0 < η) (hr : D ≤ 2 * d) :
    scale k (η/2) * D ≤ scale k η * d := by
  have hp := (scale_pos hk hη).le
  exact (show scale k (η/2) * D = scale k η * (D/2) by unfold scale; ring).le.trans
    (mul_le_mul_of_nonneg_left (by linarith only [hr]) hp)

theorem half_near (hk : 0 < k) (hη : 0 < η) (hd : 0 < d) (hr : D ≤ 2 * d) :
    scale k (η/2) * D ≤ η * d := by
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k from hk)
  refine (half_scale hk hη hr).trans (mul_le_mul_of_nonneg_right ?_ hd.le)
  exact div_le_self hη.le (by linarith only [hk'])

omit [DecidableEq I] in
theorem small_cost (ht : t.Fits A) (hC : 1 ≤ C) (hc : α ≤ C) :
    α ≤ C ^ A.card := hc.trans (le_self_pow₀ hC (card_pos.mpr ⟨t.root,ht.1⟩).ne')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction
end
