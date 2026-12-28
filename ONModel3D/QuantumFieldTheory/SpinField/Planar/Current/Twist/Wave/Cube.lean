module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Wave.Period
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Screen
public import ONModel3D.StatisticalMechanics.Susceptibility.Profile.Coset

/-! Pull the periodic phase back to an even cube. Its unsigned increment
is a uniform chemical potential plus an exact gradient, and its signed
increment is the gradient used to test the real kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Wave

open StatisticalMechanics Susceptibility NonGaussian Threshold
open PhaseDiagram.Threshold (Cube Side project)
open FixedCenter.Large (uniform)
open Profile (projection)

def network (L : Side) : Bridge.Graph (Cube L) (Cube L × Fin 3) :=
  ⟨Prod.fst,FixedCenter.Large.target (project L),fun _ => betaChi,fun _ => betaChi_pos.le⟩

theorem distinct (L : Side) (e : Cube L × Fin 3) :
    (network L).left e ≠ (network L).right e := by
  intro h
  apply PhaseDiagram.Threshold.step_ne_zero L e.2
  exact add_left_cancel (h.symm.trans (add_zero e.1).symm)

variable {L : Side} {q : ℕ} [NeZero q] (hd : 2*q ∣ L.val)

def state (x : Cube L) := turn (projection L hd x)

def phase (μ : ℝ) (x : Cube L) : ℝ := μ * (profile (projection L hd x) : ℝ)

def bias (μ : ℝ) (e : Cube L × Fin 3) : ℝ :=
  if e.2 = 0 then μ * (forward (projection L hd e.1) : ℝ) else 0

omit [NeZero q] in
theorem time (e : Cube L × Fin 3) :
    projection L hd ((network L).right e) =
      if e.2 = 0 then projection L hd e.1 + 1 else projection L hd e.1 := by
  change projection L hd (e.1 + project L (Pi.single e.2 1)) = _
  rw [map_add,PhaseDiagram.Threshold.project_step]
  by_cases h : e.2 = 0
  · simp [projection,h]
    exact map_one (ZMod.castHom hd (ZMod (2*q)))
  · simp [projection,h,Ne.symm h]

theorem compatible (μ : ℝ) : Fold.Compatible (network L) (state hd) (bias hd μ) (phase hd μ) := by
  constructor
  · intro e he
    simp only [bias]
    split
    · rename_i h
      have hp : turn (projection L hd e.1) = none ∨ turn (projection L hd e.1 + 1) = none := by
        simp only [state,time hd e,ite_eq_left h] at he
        exact he
      rw [forward_pin _ hp,Int.cast_zero,mul_zero]
    · exact rfl
  · intro e i j hi hj
    change turn (projection L hd e.1) = some i at hi
    rw [state,time] at hj
    change i = j ∧ bias hd μ e = if i then -(phase hd μ ((network L).right e) - phase hd μ e.1)
      else phase hd μ ((network L).right e) - phase hd μ e.1
    simp only [bias,phase,time hd e]
    by_cases h : e.2 = 0
    · rw [ite_eq_left h] at hj
      obtain ⟨rfl,hf⟩ := forward_free _ hi hj
      cases i <;> simp [h,hf] <;> ring
    · rw [ite_eq_right h] at hj
      simp [h,Option.some.inj (hi.symm.trans hj)]

theorem gauge_eq (μ : ℝ) :
    bias hd μ = (fun e => speed q μ * uniform e) +
      Leg.gradient (network L).left (network L).right (fun x => gauge μ (projection L hd x)) := by
  funext e
  change bias hd μ e = speed q μ * uniform e +
    (gauge μ (projection L hd ((network L).right e)) - gauge μ (projection L hd e.1))
  rw [time]
  by_cases h : e.2 = 0
  · simp [h,bias,uniform,gauge_step]
  · simp [h,bias,uniform]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Wave
end
