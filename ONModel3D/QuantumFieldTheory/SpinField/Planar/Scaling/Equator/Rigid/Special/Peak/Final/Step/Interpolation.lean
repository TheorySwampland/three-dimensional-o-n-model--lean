module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Step.Primitive
import Mathlib.Tactic.Ring

/-! Distribute the integrated error uniformly in time.
The primitive then has the two prescribed endpoint profiles
on the whole line. Only the residual on the band is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Peak Peak.Curvature Peak.Exchange
open scoped Topology

namespace Step

variable {x C : ℝ} {F P Q : ℝ → ℝ → ℝ} {g k : ℝ → ℝ}

def error (g k : ℝ → ℝ) (V : ℝ → ℝ → ℝ) (s : ℝ) :=
  g s - k s - primitive V 1 s

def interpolate (g k : ℝ → ℝ) (V : ℝ → ℝ → ℝ) (t s : ℝ) :=
  g s - primitive V t s - t * error g k V s

def velocity (g k : ℝ → ℝ) (V : ℝ → ℝ → ℝ) (t s : ℝ) :=
  V t s + error g k V s

variable {V : ℝ → ℝ → ℝ}

theorem endpoints (g k : ℝ → ℝ) (V : ℝ → ℝ → ℝ) :
    interpolate g k V 0 = g ∧ interpolate g k V 1 = k := by
  constructor
  · funext s
    simp [interpolate,primitive]
  funext s
  unfold interpolate error
  ring

theorem joint (hg : ContinuousOn g (Peak.Exchange.band x)) (hk : ContinuousOn k (Peak.Exchange.band x))
    (hv : Joint x V) :
    Joint x (interpolate g k V) ∧ Joint x (velocity g k V) := by
  have hp := primitive_joint hv
  have he := static ((hg.sub hk).sub (hp.section_curvature ⟨zero_le_one,le_rfl⟩))
  have hi := static hg
  unfold Joint at *
  exact ⟨(hi.sub hp).sub (continuous_fst.continuousOn.mul he),hv.add he⟩

theorem derivative (g k : ℝ → ℝ) (hv : Joint x V) {s t : ℝ} (hs : s ∈ Peak.Exchange.band x)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun u => -interpolate g k V u s) (velocity g k V t s) t := by
  have hd := ((primitive_deriv hv hs ht).const_sub (g s)).sub
    ((hasDerivAt_id' t).mul_const (error g k V s))
  refine hd.neg.congr_deriv ?_
  unfold velocity
  ring

structure Balance (x C : ℝ) (g k : ℝ → ℝ) (F P Q : ℝ → ℝ → ℝ) : Prop where
  deep : 4 ≤ exp x
  constant : 0 ≤ C
  start : ContinuousOn g (Peak.Exchange.band x)
  finish : ContinuousOn k (Peak.Exchange.band x)
  scalar : Joint x P
  slope : Joint x Q
  smooth : ∀ t ∈ Ioc (0:ℝ) 1, Smooth x (P t) (Q t)
  control : ∀ t ∈ Ioc (0:ℝ) 1, Controlled C x (P t)
  rate : ∀ s ∈ Peak.Exchange.band x, |error g k (speed F P Q) s| ≤ C * exp (-(2*x))

theorem equation (h : Balance x C g k F P Q) (hf : Joint x F) :
    ∃ H V, Equation x C H V P Q F ∧ H 0 = g ∧ H 1 = k := by
  have hv := speed_joint hf h.scalar h.slope
  obtain ⟨ha,hb⟩ := joint h.start h.finish hv
  refine ⟨_,_,⟨h.deep,h.constant,ha,hb,hf,fun _ hs _ ht => derivative g k hv hs ht,
    h.smooth,h.control,?_⟩,endpoints g k (speed F P Q)⟩
  intro t _ s hs
  rw [velocity,speed,show F t s + dilation (P t) (Q t) s + error g k (speed F P Q) s -
    F t s - dilation (P t) (Q t) s = error g k (speed F P Q) s by ring]
  exact h.rate s hs

end Step

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
