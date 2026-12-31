module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Pass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Panel

/-! At a sufficiently wide gap the table reading realizes a right
inverse of the retained coordinate. The graph difference then lies
in the high kernel, including its vacuum coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap

open Finset Network.Flow Network.Flow.Slot
open Recovery.Letter (Word)
open scoped Classical

variable {A E U : Type} [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {m r : ℕ} {Q : E →L[ℝ] U}

structure Menu (A : Type) (m r : ℕ) (Q : E →L[ℝ] U) where
  J : U →L[ℝ] E
  probe : Word A m → U →L[ℝ] ℝ
  right : ∀ x, Q (J x) = x
  inner : ∀ w v, (∀ i : ↥(box m), i.val ∈ box (m-r) → w i = v i) → probe w = probe v

namespace Menu

variable (M : Menu A m r Q)

def cut : E →L[ℝ] E := 1 - M.J.comp Q

omit [Fintype A] in
theorem vanish (x : E) : Q (M.cut x) = 0 := by
  change Q (x - M.J (Q x)) = 0
  rw [map_sub,M.right,sub_self]

omit [Fintype A] in
theorem bound (x : E) : ‖M.cut x‖ ≤ (1 + ‖M.J‖ * ‖Q‖) * ‖x‖ := by
  change ‖x - M.J (Q x)‖ ≤ _
  refine (norm_sub_le _ _).trans ((add_le_add le_rfl
    (M.J.le_opNorm_of_le (Q.le_opNorm x))).trans_eq ?_)
  rw [add_mul,one_mul,mul_assoc]

variable (L T R : E →L[ℝ] E)

def pass : Pass A E m r where
  advance := R.comp (T.comp (M.cut.comp L))
  edit w := -(M.probe w).comp (Q.comp L)
  inner w v h := by rw [M.inner w v h]

theorem exact_pass (v : Word A m → ℝ) (O O' : E →L[ℝ] ℝ)
    (ho : ∀ x, O x = O' (R (T (L x))))
    (hv : ∀ y, ∑ w, v w * M.probe w y = O' (R (T (M.J y)))) :
    (M.pass L T R).Exact v O O' := by
  intro x
  change O x + ∑ w, v w * (-M.probe w (Q (L x))) = O' (R (T (L x - M.J (Q (L x)))))
  simp only [mul_neg,sum_neg_distrib]
  rw [ho,hv,map_sub T,map_sub R,map_sub O',sub_eq_add_neg]

omit [Fintype A] in
theorem cost {c : ℝ} (hc : 0 ≤ c) (ht : ∀ x, Q x = 0 → ‖T x‖ ≤ c * ‖x‖) (x : E) :
    ‖(M.pass L T R).advance x‖ ≤ ‖R‖ * c * (1 + ‖M.J‖ * ‖Q‖) * ‖L‖ * ‖x‖ := by
  have h₁ := (M.bound (L x)).trans
    (mul_le_mul_of_nonneg_left (L.le_opNorm x) (by positivity))
  have h₂ := (ht _ (M.vanish (L x))).trans (mul_le_mul_of_nonneg_left h₁ hc)
  exact (R.le_opNorm_of_le h₂).trans_eq (by ring)

variable {κ H : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : Frame κ} {u γ : ℝ} {η : Wide} {h : Room F u η γ} {p : Placement F u}

omit [Fintype A] in
theorem high (P : High.Panel h p H U) (M : Menu A m r P.Q)
    (L R : Mass F u →L[ℝ] Mass F u) (n : ℕ) (x : Mass F u) :
    ‖(M.pass L (P.lift n) R).advance x‖ ≤
      ‖R‖ * (P.gain * ((P.a*γ)⁻¹)^n) * (1 + ‖M.J‖ * ‖P.Q‖) * ‖L‖ * ‖x‖ := by
  have := mul_pos P.positive h.radius
  exact M.cost L _ R (mul_nonneg (norm_nonneg _) (pow_nonneg (inv_nonneg.mpr this.le) _))
    (P.high n) x

end Menu
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap
end
