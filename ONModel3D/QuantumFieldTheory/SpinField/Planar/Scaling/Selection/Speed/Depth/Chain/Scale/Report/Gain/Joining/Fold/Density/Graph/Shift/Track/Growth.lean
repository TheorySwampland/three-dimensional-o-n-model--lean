module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Track.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Trajectory.Row
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bounds on the entire encoded arrays imply subexponential coefficient growth. In the other direction, a constant tail suffices to recover the bounded arrays at every rate. -/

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

open Meet.Trajectory (Growth Mild)
open Real (exp)

private theorem measured {S : Family ℕ X (Both E)} {γ : ℝ}
    (he : Encoded (exp (-γ)) D S) (s n : ℕ) (j : ℤ) :
    ‖D j s n‖ ≤ ‖S s n‖ * Meet.Green.discount γ j := by
  have ht := Green.discount_pos γ j
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun x => ?_
  have hr : Green.discount γ j • branch j (S s n x) = D j s n x := by
    rw [he s n x j,smul_smul,Green.discount,← Real.exp_natCast_mul,← Real.exp_add,
      show γ * (j.natAbs:ℝ) + (j.natAbs:ℝ) * -γ = 0 by ring,Real.exp_zero,one_smul]
  rw [← hr,norm_smul_of_nonneg ht.le,mul_assoc,mul_left_comm ‖S s n‖]
  exact mul_le_mul_of_nonneg_left ((Resolve.branch_bound _ _).trans ((S s n).le_opNorm x)) ht.le

theorem Paired.growth (h : Paired l w v D H) (hw : PositiveScale l w) :
    Growth l (fun s j => D j s) := by
  intro n γ hγ
  have ht : exp (-γ) ∈ Set.Ioo (0:ℝ) 1 := ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_neg_of_pos hγ)⟩
  obtain ⟨S,_,hS,_,hb,_,_⟩ := signed hw ht h.1 h.2
  obtain ⟨C,hC,he⟩ := (hb n).exists_pos
  refine ⟨C,hC.le,?_⟩
  filter_upwards [he.bound] with s hs j
  rw [norm_one,mul_one] at hs
  exact (measured hS s n j).trans (mul_le_mul_of_nonneg_right hs (Green.discount_pos _ _).le)

def Tail (D : ℤ → Family ℕ X E) (p : Family ℕ X E) : Prop :=
  ∀ s, ∃ m : ℕ, ∀ j : ℤ, m ≤ j.natAbs → D j s = p s

theorem stack [CompleteSpace E] (hp : BoundedCoeff l p) (hd : Tail D p)
    (hg : Growth l (fun s j => D j s)) {g : ℕ → ℤ} (he : ∀ i, (g i).natAbs = i) :
    Stacked l (fun i => D (g i)) := by
  let Q := fun i => D (g i) - p
  have hQ : ∀ s, ∃ m, ∀ i ≥ m, Q i s = 0 := by
    intro s
    obtain ⟨m,hm⟩ := hd s
    refine ⟨m,fun i hi => ?_⟩
    change D (g i) s - p s = 0
    rw [hm (g i) (by rwa [he]),sub_self]
  have h : Light l Q := by
    intro ε hε n
    obtain ⟨C,hC,hg'⟩ := hg n ε hε
    obtain ⟨M,hM,hm⟩ := (hp n).exists_pos
    refine ⟨C+M,by positivity,?_⟩
    filter_upwards [hg',hm.bound] with s hs hp' i
    rw [norm_one,mul_one] at hp'
    have hh := hs (g i)
    rw [Green.discount,he] at hh
    rw [add_mul]
    exact (norm_sub_le _ _).trans (add_le_add hh (hp'.trans
      (le_mul_of_one_le_right hM.le (Real.one_le_exp (by positivity)))))
  have hs := Stacked.of_light h hQ
  have ht := Stacked.constant hp
  have eq : (fun i => D (g i)) = fun i => Q i + p := funext fun _ => (sub_add_cancel _ _).symm
  rw [eq]
  exact hs.add ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Track
end
