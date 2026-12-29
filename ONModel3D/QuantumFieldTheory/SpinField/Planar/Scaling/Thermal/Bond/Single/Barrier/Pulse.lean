module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Strong
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Free

/-! A continuum bound at slightly smaller radii yields strong convergence
of a fixed unbounded pulse after conditioning on the lattice exterior. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier

open Critical Critical.Interaction Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open NonGaussian.Pairing (integrableWords_of_limit)
open scoped Topology InnerProductSpace

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {hS : IsRawField S} {u : ℕ → ℕ} {hu : ∀ i, 0 < u i} {a b ε : ℝ}
    {X : Pulse}

theorem pulse_lower (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hu i))) Q)
    (X : Pulse) (a : ℝ) (he : 0 < ε) :
    ∀ᶠ i in atTop, ‖Outer.predict (a/4) (X.value (integrableWords_of_limit hl))‖ - ε <
      ‖predicted ν (width a (u i)) (X.actual ν hS f (reciprocal (u i) (hu i)))‖ := by
  filter_upwards [lower hν hl.1 (pulse_strong (hS := hS) hl X) a (sq_pos_of_pos he)] with i hi
  rw [← inner_predicted hν, real_inner_self_eq_norm_sq] at hi
  exact sub_lt_iff_lt_add.mpr (lt_of_pow_lt_pow_left₀ 2 (add_nonneg (norm_nonneg _) he.le)
    (by linarith only [hi, mul_nonneg (norm_nonneg
      (predicted ν (width a (u i)) (X.actual ν hS f (reciprocal (u i) (hu i))))) he.le]))

theorem pulse (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (ht : Tendsto u atTop atTop)
    (hl : HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hu i))) Q)
    (hs : X.supported b) (hb : 0 < b) (hb' : b < 1/8)
    (ho : ∀ B, ‖Outer.predict (1/4) (X.value (integrableWords_of_limit hl))‖ < B →
      ∃ r : ℝ, 1/8 < r ∧ r < 1/4 ∧ Tested (X.value (integrableWords_of_limit hl)) r B) :
    Strong hS f hu (fun i => predicted ν (width 1 (u i))
      (X.actual ν hS f (reciprocal (u i) (hu i))))
      (Outer.predict (1/4) (X.value (integrableWords_of_limit hl))) := by
  refine strong hν hl.1 (pulse_strong hl X) ?_
  intro δ hδ
  obtain ⟨r,hr,hr',hx⟩ := ho _ (lt_add_of_pos_right _ (half_pos hδ))
  have h := (free hν hS hf).predict hν ht hl X hs hb hb' hr hr'
    (add_nonneg (norm_nonneg _) (half_pos hδ).le) hx (half_pos hδ)
  simpa only [add_assoc,add_halves] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier
end
