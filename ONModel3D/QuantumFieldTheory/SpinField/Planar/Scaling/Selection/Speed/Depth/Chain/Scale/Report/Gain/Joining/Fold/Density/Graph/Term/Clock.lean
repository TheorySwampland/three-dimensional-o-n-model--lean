module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Term.Address
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Term.Gate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Term.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The unmarked half and the inverse at the gate are read at different physical times. Both clocks are controlled by the same logarithmic size of the padded graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Term

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move
open Network.Flow (Frame Wide)
open WordJet (Direction)
open PowerSeries (coeff)
open scoped Topology Classical

variable {κ X P Q : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace P] [MeasurableSpace Q]
    {F : Frame κ} {l : Filter ℕ} {w : ℕ → ℝ}
    {v : Family ℕ X X} {q : Family ℕ X (Table.Map F.Tone)}

open Real (exp)


open Network.Flow (Hulled Tuning)
open Time (extent)
variable {ι : Type} [MeasurableSpace ι]
    {V V' : Hulled → Prop} {g : Hulled → Hulled} {m : Hulled → ℝ}
    {M C : ℝ}

open Real (log)
open Flow.Room (tag)

def gateTime (F : Frame κ) (a : ℤ) (p : Hulled) : ℤ :=
  a + F.octave (F.gate (tag p)).2.val

theorem measurable_gateTime (F : Frame κ) :
    Measurable (fun t : ℤ × Hulled => gateTime F t.1 t.2) :=
  measurable_fst.add (F.measurable_octave.comp (measurable_subtypeVal.comp
    (measurable_snd.comp (F.measurable_gate.comp (tag_measurable.comp measurable_snd)))))

theorem gateTime_bound (F : Frame κ) (a : ℤ) (p : Hulled) (hb : tag p ∈ F.blocked) :
    |(gateTime F a p:ℝ)| * log F.period ≤ 0 + extent F p + (1+|(a:ℝ)|)*log F.period := by
  have ho : |(F.octave (F.gate (tag p)).2.val:ℝ)| * log F.period ≤
      extent F p + log F.period := by
    have h := Time.octave_cost F 0 (F.gate (tag p)).2.val
    rw [Nat.cast_zero,sub_zero,Nat.cast_zero,zero_add,one_mul] at h
    exact h.trans (add_le_add (gate_fit hb) le_rfl)
  rw [gateTime,Int.cast_add]
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.log_pos F.period_gt).le).trans ?_
  linarith only [ho]

theorem opposite_bound (F : Frame κ) (a : ℤ) (p : Hulled) (i : Pair F) (b : Bool)
    (hb : tag p ∈ F.blocked) :
    |(Shift.stamp F (a,opposite F i b p):ℝ)| * log F.period ≤
      branchCost F (detached i b) (!b) + extent F p + (1+|(a:ℝ)|)*log F.period := by
  have h := Shift.stamp_bound F a (opposite F i b p)
  rw [Nat.cast_natAbs,Int.cast_abs] at h
  exact h.trans (add_le_add (closed_height hb (detached i b) (!b)) le_rfl)

omit [MeasurableSpace ι] in
theorem linear_price (F : Frame κ) {p : Hulled} {a t : ℤ}
    (h : |(t:ℝ)| * log F.period ≤ C + extent F p + (1+|(a:ℝ)|)*log F.period) :
    |(t:ℝ)| ≤ (C + log F.period) / log F.period +
      (1 + (log F.period)⁻¹) * (|(a:ℝ)| + extent F p) := by
  have hl := Real.log_pos F.period_gt
  apply le_of_mul_le_mul_right _ hl
  rw [add_mul,div_mul_cancel₀ _ hl.ne',mul_right_comm (1 + _),add_mul,
    inv_mul_cancel₀ hl.ne']
  have he : 0 ≤ extent F p := Time.height_nonneg F _
  linarith only [h,abs_nonneg (a:ℝ),mul_nonneg hl.le he]

theorem admissible_clock (ι : Type) [MeasurableSpace ι] (F : Frame κ) (V : Hulled → Prop)
    {f : Address ι → P} {t : P → ℤ} (ht : Measurable t) (hf : Measurable f)
    (hm : Measurable m) (hM : 0 ≤ M) (hb : ∀ p, |m p| ≤ M)
    (hc : ∀ a j p i, m p ≠ 0 → |(t (f (a,j,p,i)):ℝ)| * log F.period ≤
      C + extent F p + (1+|(a:ℝ)|)*log F.period) :
    Admissible (signed t ht) (budget ι F V) f (m ∘ graph) := by
  have h : 0 < 1 + (log F.period)⁻¹ :=
    add_pos one_pos (inv_pos.mpr (Real.log_pos F.period_gt))
  refine ⟨hf,hm.comp (measurable_graph ι),⟨M,hM,fun b => hb (graph b)⟩,
    ⟨(C + log F.period) / log F.period,_,h,?_⟩,
    ⟨(C + log F.period) / log F.period,_,h.le,?_⟩,fun _ _ _ => trivial⟩
  · rintro ⟨a,j,p,i⟩ hp
    exact linear_price F (hc a j p i hp)
  rintro ⟨a,j,p,i⟩ hp _
  exact (linear_price F (hc a j p i hp)).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg (j:ℝ))) h.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Term
end
