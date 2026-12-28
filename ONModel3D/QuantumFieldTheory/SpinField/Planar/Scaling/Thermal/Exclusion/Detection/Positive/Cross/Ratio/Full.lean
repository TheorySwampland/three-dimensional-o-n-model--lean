module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ratio.Step

/-! Recover the complete positive-time semigroup on the physical
plane. Only a unit step on that plane and the dyadic tests of the
radial energy modes are needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ratio

open Filter Function
open scoped Topology
open Selection.Threshold (Fiber level)
open Mixing (Advances RegularHeat multiplier)
open Delete.Exterior (Motion System radius_limit)

variable {ι : Type*} {l : Filter ι} [l.NeBot] {N p : ι → ℕ} {P : Fiber}
  [CompleteSpace P.E] {A : Frame P l} {G : Motion P} {x : P.E}
  {e s t b : ℝ} {J : ℕ} (h : System A G N J b) (hn : Tendsto N l atTop)

include h hn

theorem radial (ht : 0 < t) (hx : x ∈ level P.heat e) :
    step G t (G.terminal t x) = G.terminal (2*t) (multiplier 1 e • x) := by
  have hp := radius_limit hn one_pos
  have hu := unique (h.step _ _ hp) (h.double _ one_pos _ hp e _ hx)
  rw [mul_one] at hu
  have ht' (u : P.E) : G.L t (G.terminal 1 u) = G.terminal t u := by
    rw [shift _ ht one_pos,mul_one]
  rw [← ht',step,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,dilate _ ht,
    hu,shift _ ht (by norm_num),mul_comm t]

variable (hh : RegularHeat P)
include hh

theorem transfer (ht : 0 < t)
    (hp : Tendsto (fun i => (p i:ℝ) / N i) l (𝓝 t)) (x : P.E) :
    Advances A A p x (step G t x) := by
  obtain ⟨v,hv,hu⟩ := mem_closure_iff_seq_limit.mp (dense G ht x)
  refine Advances.of_limit hu (((step G t).continuous.tendsto _).comp hu) fun n => ?_
  obtain ⟨y,hy⟩ := hv n
  obtain ⟨z,hz⟩ := hh.resolve y
  have he : HasSum z.mode (z.state 0) := by
    simpa only [multiplier,pow_zero,Real.one_rpow,one_smul] using z.expansion 0
  rw [comp_apply,← hy,← hz]
  have hs := (G.terminal t).hasSum he
  refine Advances.of_limit hs ((step G t).hasSum hs) (Advances.sum fun e => ?_)
  rw [radial h hn ht (z.eigen e)]
  exact h.double _ ht _ hp e _ (z.eigen e)

theorem add (hs : 0 < s) (ht : 0 < t) (x : P.E) :
    step G (s+t) x = step G t (step G s x) := by
  have hu := (transfer h hn hh hs (radius_limit hn hs) x).comp
    (transfer h hn hh ht (radius_limit hn ht) _)
  refine unique (transfer h hn hh (by positivity) ?_ _) hu
  simp only [Nat.cast_add,add_div]
  exact (radius_limit hn hs).add (radius_limit hn ht)

theorem commute (hs : 0 < s) (ht : 0 < t) (x : P.E) :
    step G s (step G t x) = step G t (step G s x) := by
  rw [← add h hn hh ht hs,add_comm,add h hn hh hs ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ratio
end
