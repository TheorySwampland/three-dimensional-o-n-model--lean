module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Limit.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Center.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Linear

/-! Centering leaves precisely the Hilbert pairing of the localized physical tangent with the marked word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin

open Critical Reference Finset Meet.Reading
open Letter.Packet.Field (Model)
open Letter.Packet.Field.Low (Setup)
open Chain.Scale.Report.Gain.Carrier.Contact (model_positive)
open scoped Classical RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    (mark : Fin 2 → A → ℝ) (q : Letters A) (j : ℕ) (z : List Signal.Mark)

def exterior : Hilbert q :=
  (Hilbert.tests q).expand (Lag.sites j z) (Lag.product j z mark)

set_option maxHeartbeats 850000 in
theorem covariance (s : Setup v r) (y : Fin r → ℝ) :
    Lag.covariance mark j z v.q (Potential.Center.observe (model_positive v) (j^2)
      (s.potential y).val) =
    ⟪(Hilbert.sample v.q (model_positive v)).localize (box (j^2)) (s.potential y).val,
      exterior mark v.q j z⟫ := by
  have he : (Hilbert.sample v.q (model_positive v)).law (s.potential y).val = 0 := s.mean y
  rw [Lag.covariance,Meet.Fisher.expand_pair (model_positive v),
    Meet.Fisher.expand_mean (model_positive v),Lag.core,← Tests.expand_refine,
    Potential.Center.base,he,zero_mul,sub_zero,Sample.localize_apply,Sample.projection,
    Tests.expand_refine _ (Lag.central j z)]
  rfl

omit [Nonempty A] in
theorem bounded (hq : ∀ S x, 0 < entries q S x) {k : ℕ}
    {t : ℕ → List Signal.Mark} (hk : ∀ j, (t j).length = k) :
    ∃ B : ℝ, ∀ j, ‖exterior mark q j (t j)‖ ≤ B := by
  obtain ⟨C,hC⟩ := (Set.finite_range (fun x : Fin 2 × A => |mark x.1 x.2|)).bddAbove
  let H := max 0 C
  have hH : 0 ≤ H := le_max_left _ _
  refine ⟨H^k,fun n => ?_⟩
  have h (a : ↥(Lag.sites n (t n)) → A) : |Lag.product n (t n) mark a| ≤ H^k := by
    rw [Lag.product,Finset.abs_prod]
    refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => ?_) :
      _ ≤ ∏ _ : Survey.Index (t n), H).trans_eq ?_
    · exact (hC (Set.mem_range_self (((t n).get i).2.2,
        a ⟨((t n).get i).1,Lag.pinned n (t n) i⟩))).trans (le_max_right _ _)
    rw [prod_const,card_univ,Fintype.card_fin,hk]
  refine le_of_sq_le_sq ?_ (pow_nonneg hH k)
  have he : ‖exterior mark q n (t n)‖^2 =
      ∑ a, entries q (Lag.sites n (t n)) a * (Lag.product n (t n) mark a)^2 :=
    (Hilbert.sample q hq).norm_expand _ _
  rw [he]
  refine (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hq _ a).le :
    _ ≤ ∑ a, entries q (Lag.sites n (t n)) a * (H^k)^2).trans_eq ?_
  · rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h a) _
  rw [← sum_mul,Meet.Reading.total,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin
end
