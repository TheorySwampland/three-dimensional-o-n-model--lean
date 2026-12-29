module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Lower

/-! A matching upper estimate implies strong convergence of the exact
lattice predictions. The approximating tests use only the exterior. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier

open Critical Critical.Interaction Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open NonGaussian.Pairing (integrableWords_of_limit)
open scoped Topology InnerProductSpace

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {hS : IsRawField S} {u : ℕ → ℕ} {hu : ∀ i, 0 < u i} {a ε : ℝ}
    {v : Magnetic Q} {G : ℕ → Observable}

theorem exterior_approximation (hν : IsFreeBoundaryState betaChi ν)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hu i))) atTop (𝓝 Q))
    (hs : Strong hS f hu (fun i => vector ν (G i)) v)
    (h : ∀ δ > (0:ℝ), ∀ᶠ i in atTop,
      ‖predicted ν (width a (u i)) (G i)‖ ≤ ‖Outer.predict (a/4) v‖ + δ) (he : 0 < ε) :
    ∃ Y : Test, Outside (a/4) Y ∧ ‖Outer.predict (a/4) v - probe Q Y‖ < ε ∧
      ∀ᶠ i in atTop, ‖predicted ν (width a (u i)) (G i) -
        read ν hS f (reciprocal (u i) (hu i)) Y‖ < ε := by
  obtain ⟨Y,hY,hy⟩ := approximate v (a/4) (half_pos he)
  refine ⟨Y,hY,hy.trans (half_lt_self he),?_⟩
  let R := ‖Outer.predict (a/4) v‖
  have h₁ : R < Real.sqrt (R^2 + (ε/2)^2) :=
    (Real.lt_sqrt (norm_nonneg _)).mpr (lt_add_of_pos_right _ (sq_pos_of_pos (half_pos he)))
  have h₂ := pow_lt_pow_left₀ hy (norm_nonneg _) (by decide : 2 ≠ 0)
  filter_upwards [h _ (sub_pos.mpr h₁), (score_limit hν hl hs hY).eventually_const_lt
    (sub_lt_sub_left h₂ (R^2))] with i hi hj
  change ‖predicted ν (width a (u i)) (G i)‖ ≤ R + (_ - R) at hi
  rw [add_sub_cancel] at hi
  have ht := (pow_le_pow_left₀ (norm_nonneg _) hi 2).trans_eq
    (Real.sq_sqrt (by positivity))
  apply lt_of_pow_lt_pow_left₀ 2 he.le
  rw [norm_sub_sq_real]
  dsimp only at hj
  linarith only [ht,hj,sq_pos_of_pos he]

theorem strong (hν : IsFreeBoundaryState betaChi ν)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hu i))) atTop (𝓝 Q))
    (hs : Strong hS f hu (fun i => vector ν (G i)) v)
    (h : ∀ δ > (0:ℝ), ∀ᶠ i in atTop,
      ‖predicted ν (width a (u i)) (G i)‖ ≤ ‖Outer.predict (a/4) v‖ + δ) :
    Strong hS f hu (fun i => predicted ν (width a (u i)) (G i)) (Outer.predict (a/4) v) := by
  intro ε he
  obtain ⟨Y,_,hy⟩ := exterior_approximation hν hl hs h he
  exact ⟨Y,hy⟩

theorem pulse_strong
    (hl : HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hu i))) Q)
    (X : Pulse) : Strong hS f hu
      (fun i => vector ν (X.actual ν hS f (reciprocal (u i) (hu i))))
      (X.value (integrableWords_of_limit hl)) := by
  intro ε he
  obtain ⟨n,h,h'⟩ := X.cut (integrableWords_of_limit hl) he
  exact ⟨X.trim n,h,h' ν hS f u hu hl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier
end
