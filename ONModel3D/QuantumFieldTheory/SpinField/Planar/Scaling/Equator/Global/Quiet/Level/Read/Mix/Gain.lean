module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Mix.Value
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The difference of two finite-side readings is nearly additive in
a decomposition of a state. Independent approximations of the smaller
and larger algebra suffice, since both readings have a fixed test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Mix

open Filter
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F P Q : VonNeumannAlgebra H} {x y u v : H} {a : ℝ}

def gain (F P Q : VonNeumannAlgebra H) (x : H) : ℝ :=
  value F Q x - value F P x

theorem gain_unit (hx : ‖x‖ = 1) (F P Q : VonNeumannAlgebra H) :
    gain F P Q x = mutualInfo x F Q - mutualInfo x F P := by
  rw [gain,value_unit hx,value_unit hx]

theorem gain_zero (F P Q : VonNeumannAlgebra H) : gain F P Q 0 = 0 := by
  rw [gain,value_zero,value_zero,sub_zero]

theorem gain_smul (F P Q : VonNeumannAlgebra H) (ha : 0 < a) (x : H) :
    gain F P Q ((a:ℂ) • x) = a^2 * gain F P Q x := by
  rw [gain,gain,value_smul _ _ ha,value_smul _ _ ha,mul_sub]

theorem gain_nonneg (hf : Factor F) (hpq : P ≤ Q) (hq : Apart F Q) (x : H) :
    0 ≤ gain F P Q x := by
  by_cases hx : x = 0
  · rw [hx,gain_zero]
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
    (hf.mutual_mono (norm_direction hx) hpq hq) (sq_nonneg _))

private theorem gain_finite [Nontrivial H] (hf : Factor F) (hp : Factor P) (hq : Factor Q)
    (hfp : Apart F P) (hfq : Apart F Q) (x : H) :
    gain F P Q x = factorEntropy x Q + factorEntropy x (join F P) -
      factorEntropy x P - factorEntropy x (join F Q) := by
  rw [gain,value_finite hf hq hfq,value_finite hf hp hfp]
  ring

private theorem pair_finite [Nontrivial H] (hf : Factor F) (hp : Factor P) (hq : Factor Q)
    (hfp : Apart F P) (hfq : Apart F Q)
    (he : ∀ a ∈ join F Q, expect x a + expect y a = expect u a + expect v a)
    (he' : ∀ a ∈ join F P, expect x a + expect y a = expect u a + expect v a) :
    gain F P Q x + gain F P Q y ≤
      gain F P Q u + gain F P Q v + 8*(‖x‖*‖y‖ + ‖u‖*‖v‖) := by
  have h₁ := entropy_pair_le hq (fun _ ha => he _ (le_join_right _ _ ha))
  have h₂ := entropy_pair_le (hf.join_factor hp hfp) he'
  have h₃ := entropy_pair_le hp (fun _ ha => (he' _ (le_join_right _ _ ha)).symm)
  have h₄ := entropy_pair_le (hf.join_factor hq hfq) (fun _ ha => (he _ ha).symm)
  simp only [gain_finite hf hp hq hfp hfq]
  linarith only [h₁,h₂,h₃,h₄]

theorem value_limit (hf : Factor F) (hp : Apart F P) {S : ℕ → VonNeumannAlgebra H}
    (hS : Matrices atTop S P) (x : H) :
    Tendsto (fun n => value F (S n) x) atTop (𝓝 (value F P x)) := by
  by_cases hx : x = 0
  · simp only [hx,value_zero]
    exact tendsto_const_nhds
  exact ((hS.inner (direction x)).mutual_tendsto (norm_direction hx) hf hp).const_mul _

theorem gain_pair_le [Nontrivial H] (hf : Factor F) (hp : Approximable P) (hq : Approximable Q)
    (hpq : P ≤ Q) (hfq : Apart F Q)
    (he : ∀ a ∈ join F Q, expect x a + expect y a = expect u a + expect v a) :
    gain F P Q x + gain F P Q y ≤
      gain F P Q u + gain F P Q v + 8*(‖x‖*‖y‖ + ‖u‖*‖v‖) := by
  obtain ⟨S,hS⟩ := hp
  obtain ⟨T,hT⟩ := hq
  have hfp := hfq.mono le_rfl hpq
  have h (z : H) : Tendsto (fun n => gain F (S n) (T n) z) atTop (𝓝 (gain F P Q z)) :=
    (value_limit hf hfq hT z).sub (value_limit hf hfp hS z)
  refine le_of_tendsto_of_tendsto ((h x).add (h y)) (((h u).add (h v)).add_const _)
    (.of_forall fun n => ?_)
  exact pair_finite hf (hS.factor n) (hT.factor n)
    (hfp.mono le_rfl (hS.subset n)) (hfq.mono le_rfl (hT.subset n))
    (fun _ ha => he _ (join_mono le_rfl (hT.subset n) ha))
    (fun _ ha => he _ (join_mono le_rfl ((hS.subset n).trans hpq) ha))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Mix
end
