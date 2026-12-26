module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Axial
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Planar.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Result.Strict
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Output.Result

/-! Axial decay at the periodic susceptibility threshold and strict power bounds
for the two-point function and the box susceptibility of two to four components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Result

open Filter
open QuantumFieldTheory.SpinField.Critical (susceptibility)
open scoped Topology

variable {N : ℕ+}

/-- For three or four components the estimate of the change of the two columns suffices.
The same constants control the box sum and all three axes. -/
theorem strict_at_star_of_change (hN : 2 ≤ N.val) (hN4 : N.val ≤ 4)
    (change : 3 ≤ N.val → ∃ i j : Fin N, i ≠ j ∧
      Deficit.ColumnChange i j (isotropicState N (Threshold.betaStar N))) :
    ∃ ε > (0:ℝ), ∃ C > (0:ℝ), ∀ R : ℕ, 0 < R →
      (∀ a : Fin 3, spinTwoPoint (isotropicState N (Threshold.betaStar N)) (Pi.single a (R:ℤ)) ≤
        C * (R:ℝ)^(-1-ε)) ∧
      susceptibility (isotropicState N (Threshold.betaStar N)) R ≤ C * (R:ℝ)^(2-ε) := by
  rcases hN.eq_or_lt with h | h
  · have h₂ : N = 2 := Subtype.ext h.symm
    subst N
    exact Planar.star_power
  obtain ⟨i,j,hij,hc⟩ := change h
  have hs : Deficit.Setting (Threshold.betaStar N) (isotropicState N (Threshold.betaStar N)) i j :=
    ⟨Threshold.state_at_star hN, h, hN4, hij⟩
  obtain ⟨ε,hε,C,hC,hb⟩ := strict_at_star hN hN4 hij (Deficit.has_deficit_of_change hs hc)
  exact ⟨ε,hε,C,hC,fun R hR => (hb R hR).symm⟩

/-- In the range of the strict estimate, the axial limit needs no selector. -/
theorem axial_at_star_of_change (hN : 2 ≤ N.val) (hN4 : N.val ≤ 4)
    (change : 3 ≤ N.val → ∃ i j : Fin N, i ≠ j ∧
      Deficit.ColumnChange i j (isotropicState N (Threshold.betaStar N))) (k : Fin 3) :
    Tendsto (fun R : ℕ => (R:ℝ) * spinTwoPoint (isotropicState N (Threshold.betaStar N))
      (Pi.single k (R:ℤ))) atTop (𝓝 0) := by
  obtain ⟨ε,hε,C,_,hb⟩ := strict_at_star_of_change hN hN4 change
  have ht : Tendsto (fun R : ℕ => C * (R:ℝ)^(-ε)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hε).comp tendsto_natCast_atTop_atTop).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun R => mul_nonneg (Nat.cast_nonneg _) ((Threshold.state_at_star hN).point _).1) ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  have hr : 0 < (R:ℝ) := by exact_mod_cast hR
  refine (mul_le_mul_of_nonneg_left ((hb R hR).1 k) hr.le).trans_eq ?_
  rw [mul_comm, mul_assoc, ← Real.rpow_add_one hr.ne', show -1 - ε + 1 = -ε by ring]

/-- The two far legs may use the selector at the same state and under the same
quadratic lower bound. This lower bound is discharged by contradiction. -/
theorem axial_at_star_of_far (hN : 2 ≤ N.val)
    (far : 3 ≤ N.val → ∃ i j : Fin N, i ≠ j ∧
      let ν := isotropicState N (Threshold.betaStar N)
      (Combine.Quadratic ν → Far.Selected i j ν) ∧
        (Combine.Quadratic ν → Far.Selected i j ν →
          ∃ C₁ : ℝ, ∀ C, C₁ ≤ C → Far.Mixed.Second i j ν (1/16) (1/8) C)) (k : Fin 3) :
    Tendsto (fun R : ℕ => (R:ℝ) * spinTwoPoint (isotropicState N (Threshold.betaStar N))
      (Pi.single k (R:ℤ))) atTop (𝓝 0) := by
  rcases hN.eq_or_lt with h | h
  · have h₂ : N = 2 := Subtype.ext h.symm
    subst N
    exact Planar.star_axial_decay k
  obtain ⟨i,j,hij,hs,h₂⟩ := far h
  exact Backward.Double.axial_decay_of_second h (Threshold.state_at_star hN) hij hs
    (fun hq => h₂ hq (hs hq)) k

/-- The two-far-leg estimate follows from the same selector, for every shell
constant. It leaves only the selector outputs in the nonplanar case. -/
theorem axial_at_star_of_selected (hN : 2 ≤ N.val)
    (select : 3 ≤ N.val → ∃ i j : Fin N, i ≠ j ∧
      (Combine.Quadratic (isotropicState N (Threshold.betaStar N)) →
        Far.Selected i j (isotropicState N (Threshold.betaStar N)))) (k : Fin 3) :
    Tendsto (fun R : ℕ => (R:ℝ) * spinTwoPoint (isotropicState N (Threshold.betaStar N))
      (Pi.single k (R:ℤ))) atTop (𝓝 0) := by
  refine axial_at_star_of_far hN (fun h => ?_) k
  obtain ⟨i,j,hij,hs⟩ := select h
  exact ⟨i,j,hij,hs,fun hq => Far.Mixed.eventually_second h (Threshold.state_at_star hN) hij hq⟩

/-- An ordered pair of distinct spin components, chosen independently of the spatial axis. -/
theorem pair (hN : 2 ≤ N.val) : ∃ i j : Fin N, i ≠ j :=
  ⟨⟨0,by omega⟩,⟨1,by omega⟩,fun e => Nat.zero_ne_one (congrArg Fin.val e)⟩

/-- Infrared decay in any boundary state with at least three components. -/
theorem axial_of_boundary {β : ℝ} {ν : MeasureTheory.ProbabilityMeasure (SpinConfiguration N)}
    (hN : 3 ≤ N.val) (h : Threshold.BoundaryState β ν) (k : Fin 3) :
    Tendsto (fun R : ℕ => (R:ℝ) * spinTwoPoint ν (Pi.single k (R:ℤ))) atTop (𝓝 0) := by
  obtain ⟨i,j,hij⟩ := pair (N := N) (by omega)
  exact Backward.Double.axial_decay_of_selected hN h hij (Selector.selected hN h hij) k

/-- Infrared decay at the susceptibility threshold, along every integer radius. -/
theorem axial_at_star (hN : 2 ≤ N.val) (k : Fin 3) :
    Tendsto (fun R : ℕ => (R:ℝ) * spinTwoPoint (isotropicState N (Threshold.betaStar N))
      (Pi.single k (R:ℤ))) atTop (𝓝 0) := by
  rcases hN.eq_or_lt with h | h
  · have h₂ : N = 2 := Subtype.ext h.symm
    subst N
    exact Planar.star_axial_decay k
  exact axial_of_boundary h (Threshold.state_at_star hN) k

/-- A common power improvement for the three axes and the box sum in any boundary state
with three or four components. -/
theorem power_of_boundary {β : ℝ} {ν : MeasureTheory.ProbabilityMeasure (SpinConfiguration N)}
    (hN : 3 ≤ N.val) (hN4 : N.val ≤ 4) (h : Threshold.BoundaryState β ν) :
    ∃ ε > (0:ℝ), ∃ C > (0:ℝ), ∀ R : ℕ, 0 < R →
      (∀ a : Fin 3, spinTwoPoint ν (Pi.single a (R:ℤ)) ≤ C * (R:ℝ)^(-1-ε)) ∧
      susceptibility ν R ≤ C * (R:ℝ)^(2-ε) := by
  obtain ⟨i,j,hij⟩ := pair (N := N) (by omega)
  obtain ⟨ε,hε,C,hC,hb⟩ := strict_of_deficit (by omega) hN4 h hij
    (Deficit.has_deficit ⟨h,hN,hN4,hij⟩)
  exact ⟨ε,hε,C,hC,fun R hR => (hb R hR).symm⟩

/-- Strict power decay at the susceptibility threshold. The constants are chosen
before the positive integer radius and the spatial axis. -/
theorem power_at_star (hN : 2 ≤ N.val) (hN4 : N.val ≤ 4) :
    ∃ ε > (0:ℝ), ∃ C > (0:ℝ), ∀ R : ℕ, 0 < R →
      (∀ a : Fin 3, spinTwoPoint (isotropicState N (Threshold.betaStar N)) (Pi.single a (R:ℤ)) ≤
        C * (R:ℝ)^(-1-ε)) ∧
      susceptibility (isotropicState N (Threshold.betaStar N)) R ≤ C * (R:ℝ)^(2-ε) := by
  refine strict_at_star_of_change hN hN4 fun h => ?_
  obtain ⟨i,j,hij⟩ := pair hN
  exact ⟨i,j,hij,Deficit.column_change ⟨Threshold.state_at_star hN,h,hN4,hij⟩⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Result
end
