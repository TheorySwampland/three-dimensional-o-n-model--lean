module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Parameter.Parts
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A finite sum of positive parts pays the sum of the individual costs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed Real Set
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_one cut_compact cut_mem cut_smooth)
open Equator.Quiet.Profile (codim gain)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov coefficient point_bounded)
open Response (Family Smooth)
open scoped Topology ContDiff

namespace Parameter

variable {F : Frame} {w : Window} {a u v : ℝ} {z : Site}
    {Ω f g : Point 2 → ℝ} {J : Site → ℝ} {i : Fin 3}

open Source.Expansion (affine)
open Moment.Endpoint (Mode Active)

variable {b d : State w} {t p K A C : ℝ}

open Interpolate (Controlled)
open Source.Expansion (Series)

variable {n : ℕ} {x y c : Point 2} {L H : ℝ}


theorem sum_grade {v : Fin n → State w}
    (hv : ∀ i, Grade w c (v i) K) (s : Finset (Fin n)) :
    Grade w c (∑ i ∈ s, v i) (s.card*K) := by
  induction s using Finset.induction_on with
  | empty => simpa using Grade.zero w c
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
      add_comm _ (1:ℝ),add_mul,one_mul]
    exact (hv i).add ih

theorem sum_pos {v : Fin n → State w}
    (hv : ∀ i, 0 ≤ input w (v i)) (s : Finset (Fin n)) :
    0 ≤ input w (∑ i ∈ s, v i) := by
  induction s using Finset.induction_on with
  | empty => simp [input,Pi.le_def]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    simpa only [one_smul,affine] using
      (show 0 ≤ input w (v i + (1:ℝ) • ∑ j ∈ s, v j) by
        rw [linear,affine,one_smul]
        exact add_nonneg (hv i) ih)

theorem piecewise {v : Fin n → State w} (hv : ∀ i, Grade w c (v i) K)
    (s b : Finset (Fin n)) :
    let d := ∑ j ∈ b, s.piecewise (fun i => plus (v i)) (fun i => plus (-v i)) j
    Grade w c d (b.card*K) ∧ 0 ≤ input w d := by
  intro d
  constructor
  · refine sum_grade (fun i => ?_) _
    rw [Finset.piecewise]
    split
    · exact (hv i).plus_le
    exact (hv i).neg.plus_le
  refine sum_pos (fun i => ?_) _
  rw [Finset.piecewise]
  split <;> exact input_pos _

theorem normalize_parts {v : Fin n → State w} (hv : ∀ i, Grade w c (v i) K)
    (hK : 0 < K) :
    let Z := 32*((n:ℝ)+1)*K
    let u := fun i => Z⁻¹ • v i
    ∀ s b : Finset (Fin n),
      let d := ∑ j ∈ b, s.piecewise (fun i => plus (u i)) (fun i => plus (-u i)) j
      Grade w c d (1/32) ∧ 0 ≤ input w d := by
  intro Z u s b d
  have hZ : 0 < Z := by unfold Z; positivity
  obtain ⟨h,h₀⟩ := piecewise (fun i => (hv i).smul Z⁻¹) s b
  refine ⟨h.mono ?_,h₀⟩
  have hh : (b.card:ℝ) ≤ n := by exact_mod_cast (Finset.card_le_univ b).trans_eq (Fintype.card_fin _)
  rw [abs_of_pos (inv_pos.mpr hZ),mul_left_comm,inv_mul_le_iff₀ hZ]
  unfold Z
  nlinarith

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
