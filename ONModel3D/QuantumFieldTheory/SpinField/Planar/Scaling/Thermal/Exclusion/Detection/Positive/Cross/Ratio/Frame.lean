module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ratio.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Double

/-! Use dilations of the common Gibbs plane as the disk frames.
One terminal contraction then transports every radial mode for both
legs, including the adjoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ratio

open Filter
open scoped Topology
open Selection.Threshold (Fiber)
open Mixing (PositivePlane)
open Delete.Exterior (Motion System radius_limit)

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {P : Fiber} [CompleteSpace P.E]
  {A : Frame P l} {G : Motion P} {J : ℕ} {t b : ℝ}

def frame (A : Frame P l) (G : Motion P) (t : ℝ) : Frame P l :=
  if ht : 0 < t then
    { lift := fun i => (A.lift i).comp (G.L t).toLinearMap
      norm := fun x => by
        have hn := A.norm (G.L t x)
        rw [G.scale_norm ht] at hn
        exact hn }
  else A

theorem lift (A : Frame P l) (G : Motion P) (ht : 0 < t) (i : ι) (x : P.E) :
    (frame A G t).lift i x = A.lift i (G.L t x) := by
  rw [frame,dite_eq_left ht]
  rfl

theorem positive (G : Motion P) (ha : PositivePlane A) : PositivePlane (frame A G 1) := by
  intro x hx
  obtain ⟨v,hv,ht⟩ := ha x hx
  refine ⟨v,hv,?_⟩
  simpa only [lift A G one_pos,G.identity] using ht

theorem end_lift (A : Frame P l) (G : Motion P) (ht : 0 < t) (i : ι) (x : P.E) :
    (frame A G t).lift i (G.terminal 1 x) = A.lift i (G.terminal t x) := by
  rw [lift A G ht,shift G ht one_pos,mul_one]

theorem doubles (h : System A G N J b) (hn : Tendsto N l atTop) :
    Doubles N (frame A G) (G.terminal 1) := by
  intro s hs e x hx
  unfold Mixing.Advances
  simp only [end_lift A G hs,end_lift A G (mul_pos (by norm_num : (0:ℝ)<2) hs)]
  exact h.double s hs _ (radius_limit hn hs) e x hx

theorem contract [l.NeBot] (h : System A G N J b) (hn : Tendsto N l atTop) :
    ‖G.terminal 1‖ ≤ 1 :=
  (G.terminal 1).opNorm_le_bound zero_le_one fun x =>
    (G.contraction (h.contraction hn) one_pos x).trans_eq (one_mul _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ratio
end
