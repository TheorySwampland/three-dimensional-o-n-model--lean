module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Insert.Chart
import Mathlib.Tactic.Ring

/-! Split the cost before multiplying two insertions. Bounded geometric multipliers, including a signed change of weight, are applied to whole diagonals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Insert

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move
open Network.Flow (Frame Wide Hulled)
open WordJet (Direction)
open PowerSeries (coeff)
open Real (exp log)
open scoped Topology Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5100

variable {κ X P Q : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace P] [MeasurableSpace Q] {F : Frame κ}
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X}
    {q : Family ℕ X (Table.Map F.Tone)} {d : P → ℝ}
    {K H : Table.Map F.Tone → P → ℝ} {T U : ℕ → ℕ → X → P → Direction}

theorem split (ε t : ℝ) :
    exp (-(ε/2*t)) * exp (-(ε/2*t)) = exp (-(ε*t)) := by
  rw [← Real.exp_add]
  congr 1
  ring

theorem Chart.times (h : Chart l w v q d K T) (h' : Chart l w v q d H U)
    (hw : PositiveScale l w) :
    Chart l w v q d (fun z p => K z p * H z p) (fun s n x p => T s n x p * U s n x p) := by
  intro ε hε
  obtain ⟨A,Z,W,hA,hZ,hm,he,hr⟩ := h (ε/2) (half_pos hε)
  obtain ⟨B,Y,V,hB,hY,hn,hf,hs⟩ := h' (ε/2) (half_pos hε)
  refine ⟨_,_,_,Series.bounded Flow.times hA hB,Line.bilinear Flow.times hw hZ hY,
    (hm.left _ hB).trans (hn.right _ hZ.bounded),?_,fun C => ?_⟩
  · intro z p
    rw [Flow.times_apply,he,hf,mul_mul_mul_comm,split]
  filter_upwards [hr C,hs C] with s h₁ h₂ n i hi x p hp
  rw [Series.diag,PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,mul_sum]
  refine (map_sum (Table.eval p) _ _).trans (Finset.sum_congr rfl fun j hj => ?_)
  have hj' := (Nat.le_of_lt_succ (mem_range.mp hj)).trans hi
  refine (congrArg₂ (· * ·) (h₁ n j hj' x p hp)
    (h₂ n (i-j) ((Nat.sub_le i j).trans hi) x p hp)).trans ?_
  rw [mul_mul_mul_comm,split]

theorem Chart.scale (h : Chart l w v q d K T) (hw : PositiveScale l w)
    (m : P → ℝ) (hm : Measurable m)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ p, |m p| ≤ C) :
    Chart l w v q d (fun z p => m p * K z p) (fun s n x p => PowerSeries.C (m p) * T s n x p) := by
  intro ε hε
  obtain ⟨A,Z,W,hA,hZ,ha,he,hr⟩ := h ε hε
  let L := Flow.pullback id measurable_id m hm hC hb
  refine ⟨_,_,_,bounded_linear L hA,Line.linear L hZ,read_modulo L hw ha,?_,fun B => ?_⟩
  · intro z p
    change m p * W z p = _
    rw [he,mul_left_comm]
  filter_upwards [hr B] with s hs n i hi x p hp
  change m p * A s i (fun _ => x) p = _
  refine (congrArg (m p * ·) (hs n i hi x p hp)).trans ?_
  rw [PowerSeries.coeff_C_mul,mul_left_comm]

theorem Chart.constant (h : Chart l w v q d K T) (hw : PositiveScale l w) (c : ℝ) :
    Chart l w v q d (fun z p => c * K z p) (fun s n x p => PowerSeries.C c * T s n x p) :=
  h.scale hw (fun _ => c) measurable_const (abs_nonneg _) fun _ => le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Insert
end
