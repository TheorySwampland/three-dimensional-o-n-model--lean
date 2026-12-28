module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Path.Site

/-! The marked partition vanishes at zero source magnitude and has controlled radial derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Path

open Classical

namespace Network

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (g : Network V E) {x z : V} {J : E → ℝ}

theorem zero_start (hx : x ≠ z) (p : List (V × V)) (J : E → ℝ) (u : V → ℝ) :
    g.partition (g.rates J (Function.update u x 0)) ((x, z) :: p) = 0 := by
  let v := Function.update u x 0
  refine Finset.sum_eq_zero fun w _ => ?_
  by_cases h : g.Pairs w ((x,z) :: p)
  · have he : ∃ e, w e = true ∧ (g.left e = x ∨ g.right e = x) := by
      by_contra! hn
      have hh := (pairs_cons.mp h).1.preserves (· = x) (fun e he =>
        iff_of_false (hn e he).1 (hn e he).2)
      exact hx (hh.mp rfl).symm
    obtain ⟨e, he, h'⟩ := he
    refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ e) ?_) _
    have hz : g.rates J v e = 0 := by
      rcases h' with h' | h' <;> simp [rates, v, h']
    change edge (g.rates J v e) (w e) = 0
    simp [edge, hz, he]
  · simp [number, h]

theorem gradient_le (hJ : 0 ≤ J) {u : V → ℝ} (hu : 0 ≤ u)
    (x z : V) (p : List (V × V)) :
    g.gradient (g.rates J u) ((x,z) :: p) (g.speed J u x) ≤ g.advance J x z p u := by
  refine Finset.sum_le_sum fun e _ => ?_
  by_cases he : g.incident J x e = 0
  · simp [speed, he]
  have h := (g.incident_ends J x e he).partial_le (g.rates_nonneg hJ hu) z p
  have hu' : 0 ≤ g.speed J u x e := mul_nonneg (g.incident_nonneg hJ _ _) (hu _)
  refine (mul_le_mul_of_nonneg_right h hu').trans_eq ?_
  rw [marked, speed]
  ring

theorem gradient_eq (x z : V) (J : E → ℝ) (u : V → ℝ) :
    g.gradient (g.rates J u) [(x,z)] (g.speed J u x) = g.advance J x z [] u := by
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : g.incident J x e = 0
  · simp [speed, he]
  rw [(g.incident_ends J x e he).partial_eq _ z, marked, speed]
  ring

theorem deriv_start (hl : g.LoopFree J) (x z : V) (p : List (V × V)) (u : V → ℝ) (r : ℝ) :
    HasDerivAt (fun t => g.partition (g.rates J (Function.update u x t)) ((x,z) :: p))
      (g.gradient (g.rates J (Function.update u x r)) ((x,z) :: p) (g.speed J u x)) r :=
  g.partition_deriv _ (g.derivative_rates hl x u r)

end Network

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Path
end
