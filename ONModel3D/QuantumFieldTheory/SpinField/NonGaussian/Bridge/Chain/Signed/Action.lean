module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Panel.Additional
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks.Test

/-! Several further chains start from any residual graph. Their mixed reading is the exact sum over the marks spent on those chains, with the residual readings left in the graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed

open MeasureTheory Filter Set
open scoped ENNReal Topology
open Panel
variable {I J E : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J]
  [Fintype E] {g : Graph I E} {w : I → ℝ} {W : J → I → ℝ} {q Q : I → ℝ}
  {T : Occupation.Table I} {F : Reading I} {b c : Kernel I}

omit [Nonempty I] in
theorem even_at (he : Occupation.Equation g T) (ht : Probe.Nonneg Q T) (hw : 0 ≤ w)
    (hq : 0 ≤ q) (hu : q ≤ Q) (k : ℕ) :
    Probe.observe ((Probe.tap w)^[2*k] T) q =
      ENNReal.ofReal (Probe.pairing k) * iterate (mix g w w) k (Probe.observe T) q := by
  induction k generalizing q with
  | zero => simp [Probe.pairing,iterate]
  | succ k ih =>
    rw [Nat.mul_succ,Probe.step he ht hw hq hu,Probe.pairing_succ,
      ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2 * (↑(2*k+1):ℝ)),mul_assoc,iterate,
      ← act_scale _ (measurable_iterate _ (Probe.observe_measurable T) k)]
    congr 1
    exact Marks.congr _ hq fun r hr hh => ih hr (hh.trans hu)

omit [Nonempty I] [Fintype J] in
theorem paths_at (g : Graph I E) (hw : 0 ≤ w) (k : ℕ) (Y : J → I) (S : Finset J) (hq : 0 ≤ q) :
    iterate (mix g w w) k (Probe.observe (Probe.table g q (S.toList.map Y))) q =
      Z g q * ENNReal.ofReal (Probe.mixed g w k Y S q) := by
  have he := even_at (Probe.equation g q (S.toList.map Y)) (Probe.positive _ _ _) hw hq le_rfl k
  rw [Probe.mixed_observe g w k Y S hq] at he
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr (Probe.pairing_pos k)).ne'
    ENNReal.ofReal_ne_top).mp he.symm

omit [Nonempty I] in
theorem average_paths (g : Graph I E) (hw : 0 ≤ w) (hW : 0 ≤ W) (k : ℕ)
    (S : Finset J) (hq : 0 ≤ q) :
    Z g q * ENNReal.ofReal (mixed g w k W S q) =
      iterate (mix g w w) k (fun r => Z g r *
        ENNReal.ofReal (Panel.average W S (fun Y => Probe.terminal g Y S q r))) q := by
  let c (Y : J → I) := ∏ j, Panel.weight W S j (Y j)
  let D (Y : J → I) := Probe.observe (Probe.table g q (S.toList.map Y))
  have hc (Y : J → I) : 0 ≤ c Y :=
    Finset.prod_nonneg fun _ _ => weight_nonneg hW _ _ _
  have hm (Y : J → I) : Measurable (D Y) := Probe.observe_measurable _
  let F := fun (Y : J → I) r => ENNReal.ofReal (c Y) * D Y r
  have he : iterate (mix g w w) k (fun r => Z g r *
        ENNReal.ofReal (Panel.average W S (fun Y => Probe.terminal g Y S q r))) q =
      iterate (mix g w w) k (fun r => ∑ Y : J → I, F Y r) q := by
    apply Marks.iterate_congr _ _ hq
    intro r hr hu
    have hh (Y : J → I) : 0 ≤ Probe.terminal g Y S q r := by
      rw [Probe.terminal_eq _ _ _ _ hr]
      exact div_nonneg (Probe.positive g q _ 0 0 r hr hu) (vacuum_pos ..).le
    unfold Panel.average
    rw [ENNReal.ofReal_sum_of_nonneg (fun Y _ => mul_nonneg (hc Y) (hh Y)),Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ => ?_
    change Z g r * ENNReal.ofReal (c Y * _) = ENNReal.ofReal (c Y) *
      Probe.observe (Probe.table g q (S.toList.map Y)) r
    rw [Probe.terminal_observe _ _ _ _ hr,ENNReal.ofReal_mul (hc Y),mul_left_comm]
  rw [he,Marks.iterate_sum _ _ _ (f := F) (fun Y _ => (hm Y).const_mul _),mixed,Panel.average,
    ENNReal.ofReal_sum_of_nonneg (fun Y _ => mul_nonneg (hc Y)
      (Probe.mixed_nonneg g hw hq Y S k)),Finset.mul_sum]
  refine Finset.sum_congr rfl fun Y _ => ?_
  unfold F D
  rw [Marks.iterate_scale _ _ (Probe.observe_measurable _),paths_at g hw k _ _ hq,
    ENNReal.ofReal_mul (hc Y),mul_left_comm]

/-- The marks of k further chains and the reading they leave behind, from any radii. -/
theorem action_many (g : Graph I E) (hw : 0 ≤ w) (hW : 0 ≤ W) (k : ℕ) (S : Finset J)
    (hq : 0 ≤ q) :
    Z g q * ENNReal.ofReal (mixed g w k W S q) =
      ∑ U ∈ S.powerset, Marks.counted (mix g w w) (Marks.coeff W) k U
        (weighted g W (S \ U)) q := by
  let F := fun U r => Marks.price (Marks.coeff W) U q r * weighted g W (S \ U) r
  have hm (U) : Measurable (F U) :=
    (Marks.measurable_price _ _ _).mul (measurable_weighted ..)
  rw [average_paths g hw hW k S hq]
  simp_rw [Marks.counted_eq _ _ _ _ (measurable_weighted ..) hq]
  rw [← Marks.iterate_sum _ _ _ (f := F) (fun U _ => hm U)]
  apply Marks.iterate_congr _ _ hq
  intro r _ hu
  rw [Panel.split,ENNReal.ofReal_sum_of_nonneg (fun U _ => mul_nonneg (Marks.total_nonneg hW U hu)
    (Panel.background_nonneg _ hW _ _)),Finset.mul_sum]
  exact Finset.sum_congr rfl fun U _ => by
    unfold F weighted
    rw [ENNReal.ofReal_mul (Marks.total_nonneg hW _ hu),Marks.ofReal_total hW _ hu,mul_left_comm]

omit [Nonempty I] [Fintype J] in
theorem counted_iterate (b c : Kernel I) (v : J → I → ℝ≥0∞) (k m : ℕ) (S : Finset J)
    (hf : Measurable F) :
    iterate c m (Marks.counted b v k S F) = Marks.counted b v k S (iterate c m F) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterate,iterate,ih,Marks.counted_comm _ _ _ _ _ (measurable_iterate _ hf m)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed
end
