module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Place.Clear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Budget.Bound

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Budget

open Network.Flow Network.Flow.Slot Finset
open scoped Classical

variable {κ H U A : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [Fintype A]
    {F : Frame κ} {u γ : ℝ} {η : Wide} {h : Room F u η γ} {p : Placement F u}
    {m r a c : ℕ} {Ω : Type*}
    {P : High.Panel h p H U} {Z : Tests Ω A (Mass F u) m} {ρ K B J : ℝ}
theorem menu (M : Menu A m r P.Q) (T : Mass F u →L[ℝ] Mass F u)
    (hM : ‖M.J‖ ≤ K) (hT : ‖T - P.lift (c-a)‖ ≤ ((P.a*γ)⁻¹)^(c-a))
    (he : ∀ ω x, Z.read ω a x = Z.read ω c (T x))
    (hf : ∀ ω y, ∑ w, Z.row ω w * M.probe w y = Z.read ω c (T (M.J y)))
    (hρ : P.a*γ = ρ) (hac : a < c) (h₁ : 1 ≤ ρ) (hB : 1 ≤ B)
    (hj : ∀ w, ‖M.probe w‖ ≤ J)
    (hb : J*‖P.Q‖ + (P.gain+1)*(1+K*‖P.Q‖) ≤ B) :
    Bounded Z r ρ B a c ((P.gain + 1) * (1+K*‖P.Q‖)) := by
  refine Bounded.create h₁ hB hac hb (M.pass 1 T 1)
    (fun ω => M.exact_pass _ _ _ _ _ _ (he ω) (hf ω)) ?_ ?_
  case refine_2 =>
    intro w x
    change ‖-(M.probe w (P.Q x))‖ ≤ _
    rw [norm_neg,mul_assoc]
    exact ((M.probe w).le_opNorm_of_le (P.Q.le_opNorm x)).trans
      (mul_le_mul_of_nonneg_right (hj w) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  intro x
  have hp : 0 < ρ := hρ ▸ mul_pos P.positive h.radius
  have ht := P.high (c-a) (M.cut x) (M.vanish _)
  have hd := (T-P.lift (c-a)).le_of_opNorm_le hT (M.cut x)
  rw [_root_.sub_apply] at hd
  have ht' := (norm_le_norm_sub_add (T (M.cut x)) _).trans (add_le_add hd ht)
  rw [hρ,← add_mul,← one_add_mul,add_comm 1] at ht'
  have hm := (M.bound x).trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hM (norm_nonneg _))) (norm_nonneg _))
  have hg : 0 ≤ P.gain := norm_nonneg _
  change ρ^c * ‖T (M.cut x)‖ ≤ _
  refine (mul_le_mul_of_nonneg_left (ht'.trans (mul_le_mul_of_nonneg_left hm (by positivity)))
    (by positivity : 0 ≤ ρ^c)).trans_eq ?_
  rw [show ρ^c = ρ^a * ρ^(c-a) by rw [← pow_add,Nat.add_sub_of_le hac.le],inv_pow]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Budget
end
