module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Turn.Propagate

/-! A single overlap on the unit ground test detects quarter-turn
invariance on the full continuum of positive observation times. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Turn

open Filter
open scoped InnerProductSpace Topology
open Selection.Threshold (Fiber)
open Mixing (spin)
open Delete.Exterior (PointField Motion)

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {P : Fiber} {A : Frame P l}
  {K : Family N Axial.width} {ξ : ℝ → P.E} {d : ℝ} {χ : P.Charge}

theorem all (h : PointField A ξ d K) (hn : Tendsto N l atTop)
    (hf : Fixed A (ξ 1)) (s : ℝ) (hs : 0 < s) : Fixed A (ξ s) := by
  have hb (n : ℕ) : Fixed A (ξ ((2/3:ℝ)^n)) := by
    induction n with
    | zero => simpa only [pow_zero] using hf
    | succ n ih =>
      rw [pow_succ']
      exact retreat h hn (by positivity) ih
  obtain ⟨n,hlt⟩ := exists_pow_lt_of_lt_one hs (by norm_num : (2/3:ℝ) < 1)
  exact advance h hn (by positivity) hlt (hb n)

def Overlap (A : Frame P l) (χ : P.Charge) : Prop :=
  Tendsto (fun i => ⟪spin (A.test χ i),A.test χ i⟫_ℝ) l (𝓝 1)

theorem Overlap.ground (hf : Overlap A χ) : Fixed A (P.ground χ) := by
  refine saturation (u := fun i => spin (A.test χ i)) ?_ (A.unit χ) ?_
  · simpa only [spin.norm_map] using (A.unit χ).pow 2
  simpa only [one_pow,Overlap,Frame.test] using hf

theorem orbit [CompleteSpace P.E] {G : Motion P}
    (h : PointField A (G.orbit d (P.ground χ)) d K) (hn : Tendsto N l atTop)
    (hf : Overlap A χ) (s : ℝ) (hs : 0 < s) :
    Fixed A (G.orbit d (P.ground χ) s) := by
  refine all h hn ?_ s hs
  rw [G.one]
  exact smul hf.ground _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Turn
end
