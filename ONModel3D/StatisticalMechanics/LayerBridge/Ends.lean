module

public import ONModel3D.StatisticalMechanics.Lateral.Terminal

/-! Two prescribed end tests for a finite weighted column,
ising-ii/lateral.md, lines 57–66, and os/vector/bridge.md, lines 97–105.
Absorb the top test into the last edge before applying the terminal
transfer identity. The zero-length column has just one row. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge

open MeasureTheory Prism Lateral

variable {N : ℕ+} {ρ : ProbabilityMeasure (SpinConfiguration N)}
  {β : ℝ} {k : Fin 3} {B : Finset Site}

private def lastFactor (U : ℤ → C(Pattern N B × Pattern N B, ℝ))
    (G : C(Pattern N B, ℝ)) (u t : ℤ) : C(Pattern N B × Pattern N B, ℝ) :=
  if t = u then U t * G.comp ⟨Prod.snd, continuous_snd⟩ else U t

private theorem product_last (U : ℤ → C(Pattern N B × Pattern N B, ℝ))
    (G : C(Pattern N B, ℝ)) (s : ℤ) (n : ℕ) (σ : SpinConfiguration N) :
    product k B (lastFactor U G (s+n)) s (n+1) σ =
      G (rowAt k B (s+↑(n+1 : ℕ)) σ) * product k B U s (n+1) σ := by
  induction n generalizing s with
  | zero =>
    simp only [Nat.cast_zero, add_zero, product_succ, product_zero,
      ContinuousMap.one_apply, mul_one, lastFactor, ite_true, ContinuousMap.mul_apply,
      ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    exact mul_comm _ _
  | succ n ih =>
    rw [product_succ, product_succ k B U, show s + (↑n.succ : ℤ) = s+1+n by omega,
      show s + (↑(n.succ+1) : ℤ) = s+1+↑(n+1 : ℕ) by omega, ih]
    rw [show lastFactor U G (s+1+n) s = U s from ite_eq_right (by omega)]
    ac_rfl

private theorem run_last (A : Transfer (Pattern N B))
    (U : ℤ → C(Pattern N B × Pattern N B, ℝ)) (G : C(Pattern N B, ℝ)) (s : ℤ) (n : ℕ) :
    run A (lastFactor U G (s+n)) s (n+1) A.b = run A U s (n+1) (G * A.b) := by
  induction n generalizing s with
  | zero =>
    ext x
    simp only [Nat.cast_zero, add_zero, run_succ, run_zero, push_apply, lastFactor, ite_true,
      ContinuousMap.mul_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk, mul_assoc]
  | succ n ih =>
    rw [run_succ, run_succ A U, show s + (↑n.succ : ℤ) = s+1+n by omega, ih]
    rw [show lastFactor U G (s+1+n) s = U s from ite_eq_right (by omega)]

theorem integral_ends (hρ : IsGibbsState 0 ρ) (hβ : 0 ≤ β) (hB : ∀ x ∈ B, x k = 0)
    (U : ℤ → C(Pattern N B × Pattern N B, ℝ)) (s : ℤ) (n : ℕ)
    (F G : C(Pattern N B, ℝ)) :
    (∫ σ, F (rowAt k B s σ) * G (rowAt k B (s+n) σ) * product k B U s n σ *
      freeWeight β (column k B s n) σ ∂ρ.toMeasure) =
      let A := spin N B hβ
      A.pairing (F * A.b) (run A U s n (G * A.b)) := by
  cases n with
  | zero =>
    have he := hasEnd_zero hρ hβ k B s (F * G)
    simp only [Nat.cast_zero, add_zero, product_zero, ContinuousMap.one_apply, mul_one,
      run_zero, Transfer.pairing, spin_ρ, spin_b]
    simp only [ContinuousMap.mul_apply, Transfer.state_zero, spin_b] at he
    rw [he]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only [ContinuousMap.mul_apply]; ac_rfl)
  | succ n =>
    have he := terminal hρ hβ hB (lastFactor U G (s+n)) s (n+1) 0 F
    simp only [Transfer.state_zero, run_last] at he
    simpa only [Nat.add_zero, product_last, Transfer.pairing,
      spin_ρ, spin_b, ContinuousMap.mul_apply, mul_assoc] using he

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge
end
end
