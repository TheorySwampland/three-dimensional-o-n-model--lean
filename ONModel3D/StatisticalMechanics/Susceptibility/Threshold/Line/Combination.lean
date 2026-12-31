module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Test

/-! Realization of the normalized residual on the original probability
space, with the same fine mesh and the same sequence of terminal radii.
The starting wall is enlarged to contain both readings. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line

open Filter QuantumFieldTheory.SpinField Synchronous
open NonGaussian (betaChi)

variable {ν : State} {N i k : ℕ → ℕ} {U : ℕ → Reading}
    {V W : ℕ → Projection.Space ν} {s : Rate} {ρ K : ℝ}

theorem controlled (hν : IsFreeBoundaryState betaChi ν)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 95/32) (he : (2:ℝ)^ρ = s.B*s.q)
    (hN : Tendsto N atTop atTop) (hi : Tendsto i atTop atTop)
    (hk : Tendsto k atTop atTop) (ht : ∀ j, s.t ≤ k j)
    (hv : ∀ j, test ν N s (i j) (V j))
    (hu : ∀ᶠ j in atTop, Good ν (2^s.t*N j) K (U j))
    (hc : ∀ j, (grid ν N U (i j)).Controlled s (V j) (W j) (k j))
    (hn : ∀ j, ‖(grid ν N U (i j)).P (k j) (W j)‖ = 1) :
    ∃ X : ℕ → Reading, (∀ j, W j = Projection.vec ν (X j)) ∧
      (∀ᶠ j in atTop, Unit.Scalar (X j) ∧ E ν (X j) = 0) ∧
      ∀ p : Ultrafilter ℕ, (p : Filter ℕ) ≤ atTop →
        Compact.Input ν p (Projection.mesh (N ∘ i) k) (fun j => 2^s.t*N (i j)) X ρ
          ((2:ℝ)^ρ*s.growth) := by
  choose F hF using fun j => (hv j).2
  choose a b hab using fun j => (hc j).source
  let X := fun j => a j • F j - b j • U (i j)
  let M := 4 * max s.M K * s.allowance
  have hM : 0 < M := mul_pos (mul_pos (by norm_num) (s.bound.trans_le (le_max_left ..)))
    s.allowance_pos
  have hw (j) : W j = Projection.vec ν (X j) := by
    rw [(hab j).1,(hF j).1]
    simp only [X,map_sub,map_smul]
    rfl
  have hx : ∀ᶠ j in atTop, Good ν (2^s.t*N (i j)) (M * (s.B*s.q)^(k j)) (X j) := by
    filter_upwards [hi.eventually hu] with j hj
    simpa only [M,mul_assoc] using (hF j).2.combine hj (hab j).2
  refine ⟨X,hw,hx.mono fun _ h => ⟨h.scalar,h.mean⟩,?_⟩
  intro p hp
  exact Projection.controlled_input hν hρ hρ' he hM ((hN.comp hi).mono_left hp)
    (hk.mono_left hp) ht hn hc (.of_forall hw)
    ((hx.filter_mono hp).mono fun _ h => h.support)
    ((hx.filter_mono hp).mono fun _ h => h.initial)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line
