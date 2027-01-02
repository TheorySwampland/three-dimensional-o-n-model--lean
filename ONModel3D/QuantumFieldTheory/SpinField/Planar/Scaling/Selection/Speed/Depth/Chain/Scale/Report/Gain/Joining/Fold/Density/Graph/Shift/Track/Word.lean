module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Track.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Read.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Track.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Compose

/-! Extract one fixed scalar diagram from the signed table. Its time includes its own breadth, and the affine part is restored exactly for degree zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Track

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move Lag
open Lag.Ordinary (Encodes Light)
open Period (Stacked Parallel)
open Resolve (Both branch pair pair_bound)
open scoped Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5400

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X}

open Network.Flow (Frame Wide)
open Meet.Resolvent (Sequence)
open PowerSeries (coeff)
variable {κ : Type} {F : Frame κ} {o : F.Tables} {u : Wide}
    {q : Family ℕ X (Table.Map F.Tone)} {J : ℕ → ℝ}
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {R : Family ℕ X (Sequence (X × (U →L[ℝ] ℝ)))}
    {Z : Flow.Family → ℝ}

theorem affine (o : F.Tables) (u : Wide) (b : Flow.Family) :
    ∃ L : Table.Map F.Tone →L[ℝ] ℝ, ∀ z,
      Read.scalar o u b 0 + L z = Read.scalar o u b z := by
  by_cases h : ∃ t : F.Tone, t.val.val = Flow.shrink F.ratio.val F.period F.period_pos b
  · obtain ⟨t,ht⟩ := h
    refine ⟨Layer.load F u.val t • Table.eval t,fun z => ?_⟩
    rw [Read.scalar_in o u ht,Read.scalar_in o u ht,
      show (0:Table.Map F.Tone) t = 0 by rfl,mul_zero,zero_add]
    rfl
  exact ⟨0,fun z => by rw [Read.scalar_out o u b h,Read.scalar_out o u b h,
    _root_.zero_apply,add_zero]⟩

theorem constant (c : ℝ) :
    Evaluates l w q (fun _ => c) (fun _ => constFormalMultilinearSeries ℝ X c) := by
  refine ⟨bounded_constant _,fun y _ => Agree.eq fun m => .of_forall fun z => ?_⟩
  simp only [values,jet_eq_sum,Finset.sum_range_succ',term,Function.comp_apply,
    constFormalMultilinearSeries_apply_succ,_root_.zero_apply,Finset.sum_const_zero,zero_add]
  rfl

theorem word (hZ : Flow.Steady F.cost F.period_pos o Z)
    (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (h : State l w v (visit w J R q) q (F.slice o u.width)) (b : Flow.Family) :
    ∃ (D : ℤ → Family ℕ X ℝ) (P : Family ℕ X ℝ), State l w v D P (Z b) ∧
      Evaluates l w q (Read.scalar o u b) P ∧
      ∀ B : ℝ, ∀ᶠ s in l, ∀ n i, i ≤ n → ∀ x (a : ℤ), |(a:ℝ)| ≤ B * window w s →
        D a s i (fun _ => x) = coeff i (Read.word o u R q s n x a b) := by
  obtain ⟨L,hL⟩ := affine o u b
  let c := Read.scalar o u b 0
  let t := Flow.period F.ratio.val F.period b
  let K : Family ℕ X ℝ := fun _ => constFormalMultilinearSeries ℝ X c
  have hk : State l w v (fun _ => K) K c := State.fixed hw (bounded_constant c) tendsto_const_nhds
  have hs := hk.add ((h.shift hw t).read hw L)
  have he : c + L (F.slice o u.width) = Z b :=
    (hL _).trans (by rw [Read.scalar,F.put_slice,hZ u])
  rw [he] at hs
  refine ⟨_,_,hs,?_,fun B => ?_⟩
  · rw [← show (fun z => c + L z) = Read.scalar o u b from funext hL]
    exact (constant c).add (Evaluates.linear L h.bounded)
  filter_upwards [Shift.window_stamp hw hJ F (Time.height F b) B,hw.large]
    with s h₀ hu n i hi x a ha
  have hj : ((t+a).natAbs:ℝ) ≤ Meet.Weight.threshold w J s :=
    h₀ a b ha (le_mul_of_one_le_right (Time.height_nonneg _ _) hu)
  change K s i (fun _ => x) + L (visit w J R q (t+a) s i (fun _ => x)) = _
  rw [visit,ite_eq_left hj,Read.coeff_word o u R q s n x a b hi]
  cases i with
  | zero => exact hL _
  | succ i =>
    simp only [K,constFormalMultilinearSeries_apply_succ,_root_.zero_apply,zero_add,
      Read.layer,ite_eq_right (Nat.succ_ne_zero _)]
    rw [← hL (Clock.signed _ _ _ _ _ _),add_sub_cancel_left]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Track
end
