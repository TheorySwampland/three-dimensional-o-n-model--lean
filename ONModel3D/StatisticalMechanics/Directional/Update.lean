module

public import ONModel3D.StatisticalMechanics.Directional.Continuity
public import ONModel3D.StatisticalMechanics.Directional.Resample

/-! Continuous posterior updates depend only on the exterior spins,
ising-ii/random.md, lines 112–114. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional.Channel

variable {N : ℕ+} {β : ℝ} (M : Channel N β) (B : Finset Site) (z : M.Record)

def update (F : C(SpinConfiguration N,ℝ)) : C(SpinConfiguration N,ℝ) :=
  ⟨fun σ => M.mean B z (exterior σ) σ F, by
    have he : Continuous (exterior (N := N)) := continuous_pi fun p => continuous_apply p.2
    have hc := (M.continuous_mean B z F.continuous).comp' (he.prodMk continuous_id)
    exact hc⟩

theorem update_apply (F : C(SpinConfiguration N,ℝ)) (σ : SpinConfiguration N) :
    M.update B z F σ = M.mean B z (exterior σ) σ F := rfl

theorem update_fill (F : C(SpinConfiguration N,ℝ)) (σ : SpinConfiguration N) (η : Pattern N B) :
    M.update B z F (fillRegion B σ η) = M.update B z F σ := by
  have he : Agrees B (exterior (fillRegion B σ η)) (exterior σ) := by
    intro i _ j hj
    simp only [exterior, fillRegion, dite_eq_right (mem_outside.mp hj).2]
  rw [M.update_apply, M.update_apply, M.mean_agree z he]
  exact M.mean_eq B z (exterior σ) fun ξ => congrArg F (fill_twice B σ η ξ)

theorem resample_pos (σ : SpinConfiguration N) :
    0 < resample β B (M.observation B z) σ := by
  simp only [resample, finiteExpectation, observation_apply, M.factor_fill]
  exact div_pos (M.normal_pos B z (exterior σ) σ) (partition_pos β B (fun x => (σ x).val))

theorem resample_nonneg (σ : SpinConfiguration N) :
    0 ≤ resample β B (M.observation B z) σ :=
  (M.resample_pos B z σ).le

end QFTModel.ONModel3D.StatisticalMechanics.Directional.Channel
end
end
