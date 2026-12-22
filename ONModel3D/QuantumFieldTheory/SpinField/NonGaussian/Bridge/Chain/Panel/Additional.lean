module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Panel.Reading

/-! After any prefix the next probe sees absolute holding times from the actual remaining radii. Positive summation moves the position averages inside that chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Panel

open MeasureTheory Filter Set
open scoped ENNReal Topology
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] [Nonempty I]
  {W : J → I → ℝ} {U S : Finset J} {q r : I → ℝ}

variable [DecidableEq I] {E : Type} [Fintype E] {g : Graph I E} {w : I → ℝ} {k : ℕ}

omit [Nonempty I] in
theorem average_action (g : Graph I E) (hw : 0 ≤ w) (hW : 0 ≤ W)
    (S : Finset J) (hq : 0 ≤ q) :
    Z g q * ENNReal.ofReal (mixed g w 1 W S q) =
      act (mix g w w) (fun r => Z g r *
        ENNReal.ofReal (average W S (fun Y => Probe.terminal g Y S q r))) q := by
  let c (Y : J → I) := ∏ j, weight W S j (Y j)
  let D (Y : J → I) := Probe.observe (Probe.table g q (S.toList.map Y))
  have hc (Y : J → I) : 0 ≤ c Y :=
    Finset.prod_nonneg fun _ _ => weight_nonneg hW _ _ _
  have hh (r : I → ℝ) (hr : 0 ≤ r) (hu : r ≤ q) :
      ∀ Y : J → I, 0 ≤ Probe.terminal g Y S q r := by
    intro Y
    rw [Probe.terminal_eq _ _ _ _ hr]
    exact div_nonneg (Probe.positive g q _ 0 0 r hr hu) (vacuum_pos ..).le
  let F := fun (Y : J → I) r => ENNReal.ofReal (c Y) * D Y r
  have hm (Y : J → I) : Measurable (D Y) := Probe.observe_measurable _
  have he : act (mix g w w) (fun r => Z g r *
        ENNReal.ofReal (average W S (fun Y => Probe.terminal g Y S q r))) q =
      act (mix g w w) (fun r => ∑ Y : J → I, F Y r) q := by
    apply Marks.congr _ hq
    intro r hr hu
    unfold average
    rw [ENNReal.ofReal_sum_of_nonneg (fun Y _ => mul_nonneg (hc Y) (hh r hr hu Y)),Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ => ?_
    change Z g r * ENNReal.ofReal (c Y * _) = ENNReal.ofReal (c Y) *
      Probe.observe (Probe.table g q (S.toList.map Y)) r
    rw [Probe.terminal_observe _ _ _ _ hr,ENNReal.ofReal_mul (hc Y),mul_left_comm]
  rw [he,Marks.act_sum _ _ (f := F) (fun Y _ => (hm Y).const_mul _),mixed,average,
    ENNReal.ofReal_sum_of_nonneg (fun Y _ => mul_nonneg (hc Y)
      (Probe.mixed_nonneg g hw hq Y S 1)),Finset.mul_sum]
  refine Finset.sum_congr rfl fun Y _ => ?_
  unfold F D
  rw [act_scale _ (Probe.observe_measurable _),Probe.remaining g hw _ _ hq]
  exact by rw [ENNReal.ofReal_mul (hc Y),mul_left_comm]

def weighted (g : Graph I E) (W : J → I → ℝ) (S : Finset J) (r : I → ℝ) :=
  Z g r * ENNReal.ofReal (background g W S r)

omit [Nonempty I] in
theorem measurable_weighted (g : Graph I E) (W : J → I → ℝ) (S : Finset J) :
    Measurable (weighted g W S) := (measurable_Z _).mul (continuous_background ..).measurable.ennreal_ofReal

theorem action (g : Graph I E) (hw : 0 ≤ w) (hW : 0 ≤ W) (S : Finset J)
    (hq : 0 ≤ q) :
    Z g q * ENNReal.ofReal (mixed g w 1 W S q) =
      ∑ U ∈ S.powerset, act (Marks.assigned (Marks.coeff W) U (mix g w w))
        (weighted g W (S \ U)) q := by
  let F := fun U r => Marks.price (Marks.coeff W) U q r * weighted g W (S \ U) r
  have hm (U) : Measurable (F U) :=
    (Marks.measurable_price _ _ _).mul (measurable_weighted ..)
  rw [average_action g hw hW S hq]
  simp_rw [Marks.assigned_eq _ _ _ (measurable_weighted ..)]
  rw [← Marks.act_sum _ _ (f := F) (fun U _ => hm U)]
  apply Marks.congr _ hq
  intro r _ hu
  rw [split,ENNReal.ofReal_sum_of_nonneg (fun U _ => mul_nonneg (Marks.total_nonneg hW U hu)
    (background_nonneg _ hW _ _)),Finset.mul_sum]
  exact Finset.sum_congr rfl fun U _ => by
    unfold F weighted
    rw [ENNReal.ofReal_mul (Marks.total_nonneg hW _ hu),Marks.ofReal_total hW _ hu,mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Panel
end
