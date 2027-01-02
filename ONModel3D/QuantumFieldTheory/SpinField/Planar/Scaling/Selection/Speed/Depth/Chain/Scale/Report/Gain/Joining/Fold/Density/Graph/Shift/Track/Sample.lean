module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Track.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Local

/-! Replace visits outside the actual threshold by the reference table before taking a nonlinear function. The replacement leaves every logarithmic window unchanged and keeps all constant terms near a common base. -/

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

variable {X E V F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X} {k C : ℕ}
    {D H : ℤ → Family ℕ X E} {p : Family ℕ X E}

open Meet.Resolvent (Sequence)

variable {J : ℕ → ℝ} {d : ℕ → X} {o : E}
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {R : Family ℕ X (Sequence (X × (U →L[ℝ] ℝ)))}

def visit (w J : ℕ → ℝ) (R : Family ℕ X (Sequence (X × (U →L[ℝ] ℝ))))
    (p : Family ℕ X E) (j : ℤ) : Family ℕ X E :=
  fun s => if (j.natAbs:ℝ) ≤ Meet.Weight.threshold w J s then Clock.signed R p j s else p s

theorem visit_tail : Tail (visit w J R p) p := by
  intro s
  obtain ⟨L,hL⟩ := exists_nat_gt (Meet.Weight.threshold w J s)
  exact ⟨L,fun j hj => ite_eq_right (not_le.mpr (hL.trans_le (Nat.cast_le.mpr hj)))⟩

theorem visit_limit (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (ho : Tendsto (fun s => origin (p s)) l (𝓝 o)) :
    Tendsto (fun z : ℕ × ℤ => origin (visit w J R p z.2 z.1)) (l ×ˢ ⊤) (𝓝 o) := by
  intro S hS
  refine (all_iff (P := fun s i => origin (visit w J R p i s) ∈ S)).mpr ?_
  have hh : ∀ᶠ s in l, origin (p s) ∈ S := ho hS
  filter_upwards [hh,Ordinary.previous hw hJ hh] with s hs hg i
  rw [visit]
  split_ifs with hi
  · rw [Clock.signed,origin_comp]
    exact hg i hi
  exact hs

theorem visit_growth (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hg : Meet.Trajectory.Growth l (fun s => Meet.Trajectory.layer (R s))) (hp : BoundedCoeff l p) :
    Meet.Trajectory.Growth l (fun s j => visit w J R p j s) := by
  intro n ε hε
  obtain ⟨M,hM,h⟩ := ((Ordinary.argument_growth hg).comp
    (Ordinary.past_growth hw hJ hp)) n ε hε
  obtain ⟨C,hC,hc⟩ := (hp n).exists_pos
  refine ⟨max M C,hM.trans (le_max_left ..),?_⟩
  filter_upwards [h,hc.bound] with s hs ht i
  have hu := Green.discount_one hε.le i
  rw [visit]
  split_ifs with hi
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left M C) (Green.discount_pos _ _).le)
    simpa only [Ordinary.past,ite_eq_left hi,Clock.signed] using hs i
  rw [norm_one,mul_one] at ht
  exact ht.trans ((le_mul_of_one_le_right hC.le hu).trans
    (mul_le_mul_of_nonneg_right (le_max_right M C) (Green.discount_pos _ _).le))

theorem state [CompleteSpace E]
    (hm : ∀ k, Clock.Motion l w J k R d v) (hf : Period.Forward l w J R v)
    (hp : BoundedCoeff l p) (ht : Translates l w d p (fun s => p (s+1)))
    (ho : Tendsto (fun s => origin (p s)) l (𝓝 o)) :
    State l w v (visit w J R p) p o := by
  let m := hm 1
  have hg := visit_growth m.positive m.common m.growth hp
  have h (up : Bool) : Parallel l w v (fun i => visit w J R p (Period.time up i)) (fun _ => p) := by
    have he := Period.parallel_sample hm hf hp ht up
    refine (Parallel.local m.positive (stack hp visit_tail hg (Period.time_abs up)) he.left ?_).trans he
    intro n b
    filter_upwards [lag_window m.positive m.common m.next b 1] with s hs i hi x
    have h₀ := (hs i (by omega)).1
    rw [visit,Period.time_abs,ite_eq_left h₀,Period.sample,lagCut,ite_eq_left h₀]
  exact ⟨⟨h true,h false⟩,visit_tail,visit_limit m.positive m.common ho,ho,hp⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Track
end
