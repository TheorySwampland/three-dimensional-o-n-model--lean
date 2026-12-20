module

public import ONModel3D.StatisticalMechanics.Prism.Transfer

/-! Positive powers of the free transfer kernel, ising-ii/lateral.md,
lines 34–74, and os/vector/bridge.md, lines 97–115. The index r counts
the intermediate rows, so the kernel represents r+1 transfer steps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge

open MeasureTheory Prism

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] [T2Space X]
variable (A : Transfer X)

private theorem continuous_evolve_comp {f : X → C(X, ℝ)} (hf : Continuous f) :
    Continuous (fun x => A.evolve (f x)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hc : Continuous (fun p : (X × X) × X => A.T p.1.2 p.2 * f p.1.1 p.2) :=
    ((A.T.continuous.comp (continuous_snd.comp continuous_fst)).eval continuous_snd).mul
      ((hf.comp (continuous_fst.comp continuous_fst)).eval continuous_snd)
  simpa only [Measure.restrict_univ, Transfer.evolve_apply] using!
    continuous_parametric_integral_of_continuous (μ := A.ρ)
      (f := fun p : X × X => fun y => A.T p.2 y * f p.1 y) hc isCompact_univ

def power (r : ℕ) : C(X, C(X, ℝ)) :=
  ⟨fun x => A.evolve^[r] (A.T x), by
    induction r with
    | zero => exact A.T.continuous
    | succ r ih =>
      simp only [Function.iterate_succ_apply']
      exact continuous_evolve_comp A ih⟩

theorem power_zero : power A 0 = A.T := by ext; rfl

theorem power_succ (r : ℕ) (x : X) : power A (r+1) x = A.evolve (power A r x) :=
  Function.iterate_succ_apply' A.evolve r (A.T x)

theorem continuous_power (r : ℕ) : Continuous fun p : X × X => power A r p.1 p.2 :=
  ((power A r).continuous.comp continuous_fst).eval continuous_snd

theorem power_pos (r : ℕ) (x y : X) : 0 < power A r x y := by
  induction r generalizing y with
  | zero => rw [power_zero]; exact A.T_pos _ _
  | succ r ih =>
    rw [power_succ, Transfer.evolve_apply]
    exact A.positive_integral ((A.T y).continuous.mul (power A r x).continuous)
      fun z => mul_pos (A.T_pos y z) (ih z)

theorem power_add (r m : ℕ) (x y : X) :
    power A (r+m+1) x y = A.pairing (power A r x) (power A m y) := by
  induction m generalizing r with
  | zero =>
    rw [Nat.add_zero, power_succ, power_zero, Transfer.pairing_symm]
    rfl
  | succ m ih =>
    rw [power_succ A m, Transfer.evolve_symm, ← power_succ, ← ih,
      show r + m.succ + 1 = r + 1 + m + 1 by omega]

theorem power_symm (r : ℕ) (x y : X) : power A r x y = power A r y x := by
  cases r with
  | zero => rw [power_zero]; exact A.symm x y
  | succ r =>
    simpa only [Nat.add_zero, Nat.zero_add] using
      (power_add A r 0 x y).trans ((A.pairing_symm _ _).trans (power_add A 0 r y x).symm)

theorem power_diagonal (r : ℕ) (x : X) :
    power A (2*r+1) x x = ∫ y, (power A r x y)^2 ∂A.ρ := by
  rw [two_mul, power_add, Transfer.pairing]
  simp only [sq]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge
end
end
