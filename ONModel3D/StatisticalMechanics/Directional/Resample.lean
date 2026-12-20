module

public import ONModel3D.StatisticalMechanics.Directional.Posterior

/-! Disintegrate an actual Gibbs resampling by the finite record,
ising-ii/random.md, line 114. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional.Channel

open MeasureTheory

variable {N : ℕ+} {β : ℝ} (M : Channel N β) (B : Finset Site) (z : M.Record)

def observation : C(SpinConfiguration N,ℝ) :=
  ⟨M.likelihood B z, M.likelihood_continuous B z⟩

def observed (F : C(SpinConfiguration N,ℝ)) : C(SpinConfiguration N,ℝ) :=
  M.observation B z * F

theorem observation_apply (τ : SpinConfiguration N) :
    M.observation B z τ = M.likelihood B z τ := rfl

theorem observed_apply (F : C(SpinConfiguration N,ℝ)) (τ : SpinConfiguration N) :
    M.observed B z F τ = M.likelihood B z τ * F τ := rfl

theorem factor_fill (σ : SpinConfiguration N) (η : Pattern N B) :
    M.likelihood B z (fillRegion B σ η) * weight β B (fun x => (σ x).val) η =
      M.factor B z (exterior σ) (fillRegion B σ η) := by
  have hs (x y : Site) : selected B (exterior σ) (fillRegion B σ η) x y =
      fillRegion B σ η x := by
    by_cases hx : x ∈ B <;> simp [selected, exterior, fillRegion, hx]
  rw [mul_comm, weight_fill, factor]
  simp only [energy, term, hs, target]

theorem resample_eq (σ : SpinConfiguration N) (F : C(SpinConfiguration N,ℝ)) :
    resample β B (M.observed B z F) σ =
      resample β B (M.observation B z) σ * M.mean B z (exterior σ) σ F := by
  have he (η : Pattern N B) :
      M.observed B z F (fillRegion B σ η) * weight β B (fun x => (σ x).val) η =
        M.factor B z (exterior σ) (fillRegion B σ η) * F (fillRegion B σ η) := by
    rw [observed_apply, mul_right_comm, M.factor_fill]
  let Z := ∫ η, weight β B (fun x => (σ x).val) η ∂reference N B
  simp only [resample, finiteExpectation, he, observation_apply, M.factor_fill]
  change prior B σ (fun τ => M.factor B z (exterior σ) τ * F τ) / Z =
    M.normal B z (exterior σ) σ / Z * M.mean B z (exterior σ) σ F
  rw [mean, div_mul_div_comm, mul_comm Z, mul_div_mul_left _ _ (M.normal_pos _ _ _ _).ne']

end QFTModel.ONModel3D.StatisticalMechanics.Directional.Channel
end
end
