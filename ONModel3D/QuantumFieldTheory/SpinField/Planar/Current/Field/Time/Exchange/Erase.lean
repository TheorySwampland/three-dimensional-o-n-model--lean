module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Exchange.Free
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Deletion.Ratio

/-! Erasing the external field affects the terminal vacuum, but no
physical jump. Compare this vacuum on each interval below the
starting radii, both for one line and for two marked lines. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Exchange

open MeasureTheory NonGaussian Bridge
open Scaling.Thermal.Length
open scoped ENNReal
open Trail (line Radius)
open Scaling.Thermal.Length.Weak (ghost)


variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E)
    {f : I → ℝ} (hf : 0 ≤ f) {u : ℝ}

omit [Fintype I] [Fintype E] in
private theorem weaken_zero (q : I → ℝ) :
    (attach G hf).weaken (Source.table q 0) =
      (ghost G ∅ (le_rfl : (0:ℝ) ≤ 0)).weaken (Source.table q 0) := by
  funext e
  cases e <;> simp [Graph.weaken,Source.table,attach,ghost]

theorem vacuum_zero (q : I → ℝ) :
    vacuum (attach G hf) (Source.table q 0) = vacuum G q := by
  have he := Scaling.Thermal.Length.Weak.vacuum_erase G ∅ (le_rfl : (0:ℝ) ≤ 0) (Source.table q 0)
  rw [Source.table_erase] at he
  refine Eq.trans ?_ he
  rw [vacuum,vacuum,weaken_zero G hf]
  rfl

theorem response_zero (q : I → ℝ) (x i : I) :
    response (attach G hf) (Source.table q 0) (some x) (some i) = response G q x i := by
  have he := Scaling.Thermal.Length.Weak.response_erase G ∅ (le_rfl : (0:ℝ) ≤ 0)
    (Source.table q 0) x i
  rw [Source.table_erase] at he
  refine Eq.trans ?_ he
  rw [response,response,weaken_zero G hf]
  rfl

omit [Fintype I] [Fintype E] [DecidableEq I] in
theorem table_mono {q r : I → ℝ} {v : ℝ} (hr : r ≤ q) (hv : v ≤ u) :
    Source.table r v ≤ Source.table q u := by
  rintro (_|i)
  · exact hv
  exact hr i

theorem response_le (hu : 0 ≤ u) (q : I → ℝ) (x i : I) :
    response G q x i ≤ response (attach G hf) (Source.table q u) (some x) (some i) :=
  (response_zero G hf q x i).ge.trans
    (response_mono _ (table_mono le_rfl hu) _ _)

theorem cross (hu : 0 ≤ u) {r q : Radius I} (hr : r.val ≤ q.val) :
    bare G q * partition G hf u r ≤ partition G hf u q * bare G r := by
  rw [bare_apply,bare_apply,← vacuum_zero G hf q.val,← vacuum_zero G hf r.val,
    partition_apply,partition_apply,mul_comm,mul_comm (vacuum _ (Source.table q.val u))]
  let W := attach G hf
  have hs : Source.table r.val u ≤ Source.table q.val u := table_mono hr le_rfl
  refine OrderedPhase.Radial.rotor_partition_lattice W.charge
    (W.weaken_nonneg (Source.table r.val 0)) (W.weaken_mono (table_mono le_rfl hu))
    (W.weaken_mono (table_mono hr le_rfl)) ?_
  intro e
  rw [Pi.sub_apply,Pi.sub_apply]
  cases e with
  | inl e => simp [Graph.weaken,attach,Source.table]
  | inr i =>
    have hz (q : I → ℝ) : W.weaken (Source.table q 0) (.inr i) = 0 := by
      simp [W,Graph.weaken,attach,Source.table]
    rw [hz,hz,sub_zero,sub_zero]
    exact W.weaken_mono hs _

private theorem compare (hu : 0 ≤ u) (q : Radius I) :
    ∀ r : Radius I, r.val ≤ q.val →
      (bare G q • partition G hf u) r ≤ (partition G hf u q • bare G) r :=
  fun _ hr => cross G hf hu hr

theorem line_upper (hu : 0 ≤ u) (q : Radius I) (x i : I) :
    line G x i (partition G hf u) q ≤ partition G hf u q * response G q.val x i := by
  have h := line_mono G (q := q) (compare G hf hu q) x i
  rw [map_smul,map_smul,ContinuousMap.smul_apply,ContinuousMap.smul_apply,smul_eq_mul,
    smul_eq_mul,line_bare_apply] at h
  exact le_of_mul_le_mul_left (h.trans_eq (by ring)) (bare_pos G q)

theorem pair_upper (hu : 0 ≤ u) (q : Radius I) (x z i : I) :
    line G x i (line G z i (partition G hf u)) q ≤
      partition G hf u q * (pairResponse G q.val x z i / 2) := by
  have h := line_mono G (q := q) (F := line G z i (bare G q • partition G hf u))
    (H := line G z i (partition G hf u q • bare G))
    (fun r hr => line_mono G (q := r)
      (fun s hs => compare G hf hu q s (hs.trans hr)) z i) x i
  simp only [map_smul,ContinuousMap.smul_apply,smul_eq_mul,paired_bare] at h
  exact le_of_mul_le_mul_left (h.trans_eq (by ring)) (bare_pos G q)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Exchange
end
