module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Sum.Series
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Recover signed cubic weights from the Euclidean radiality retained by a moving sensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian Stress.Fixed MeasureTheory
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame cut)
open Source.Lattice (Window)
open Source.Insertion (coefficient)

namespace Near

variable {F : Frame} {w : Window} {B H G K r d l M a q p C L u v : ℝ}
    {g : Primitive.Control} {f ω : Point 2 → ℝ}
    {W X J : Site → ℝ} {i : Fin 3} {n : ℕ} {c : Point 2}

def cap (F : Frame) (w : Window) (d : ℝ) (J : Site → ℝ) (z : Site) :=
  if ‖F.position z‖ ≤ d then J z * (cut w.L (F.position z) * (1-cut w.a (F.position z))) else 0

theorem cap_window (ha : 0 < w.a) (hl : 0 < w.L)
    (hj : Weight F 1 c J) (hd : d ≤ depth c/100) :
    F.RadialWindow (F.extent w.L) w.a d (cap F w d J) := by
  have hr := Frame.radial_cut F ha hl le_rfl
  constructor
  · intro z hz
    unfold cap at hz
    split at hz
    · rename_i he
      have hu := hr.support z (right_ne_zero_of_mul hz)
      exact ⟨hu.1,hu.2.1,he⟩
    contradiction
  · intro z
    unfold cap
    split
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hj.bound z)).trans (hr.bound z)
    simp
  · intro p b z
    unfold cap
    rw [F.position_sites]
    split
    · rename_i he
      have hz := he.trans hd
      rw [hr.cubic p b z,hj.radial _ z (by rw [F.position_sites,one_mul]; exact hz)
        (by rw [one_mul]; exact hz) (by simp only [radius,Source.Flux.square_cubic])]
    rfl

theorem ring (F : Frame) (w : Window) (d : ℝ) (J : Site → ℝ) (i : Fin 3) (z : Site) :
    F.ringMoment (cap F w d J) i z =
      (if ‖F.position z‖ ≤ d then J z else 0) * coefficient F w.a w.L i z := by
  unfold Frame.ringMoment cap Source.Insertion.coefficient
  split <;> ring

theorem cap_zero (hd : d ≤ w.a) (ha : 0 < w.a) (z : Site) :
    cap F w d J z = 0 := by
  unfold cap
  split
  · rename_i hz
    rw [Equator.Quiet.Profile.Insertion.cut_one ha (hz.trans hd),sub_self,mul_zero,mul_zero]
  rfl

end Near

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
