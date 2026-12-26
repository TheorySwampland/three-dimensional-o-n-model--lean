module

public import ONModel3D.StatisticalMechanics.Susceptibility.Ray.Mono
public import ONModel3D.StatisticalMechanics.Susceptibility.Ray.Scale

/-! The finite XY phase estimate of window (3)–(4), with both temperatures
and an arbitrary dominating field on a common graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Ray

theorem compare {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (u v : E → V) {J A : E → ℝ} {w w' : V → ℝ}
    (hJ : ∀ e, 0 ≤ J e) (hA : ∀ e, J e ≤ A e)
    (hw : ∀ x, 0 ≤ w x) (hw' : ∀ x, w x ≤ w' x) (f : V → ℝ) :
    form (T u v J 0) w f ≤ Real.exp (1 / 2) * (1 + total (T u v J 0) w) *
      form (T u v A w') w' f := by
  have ht := total_nonneg u v hJ hw
  obtain ⟨q,hq,hle,hsmall,hform⟩ := exists_small hw ht
  have h := (form_small u v hJ hq hsmall f).trans
    (mul_le_mul_of_nonneg_left (mono u v hJ hA hq (fun x => (hle x).trans (hw' x)) f)
      (Real.exp_pos _).le)
  rw [hform f]
  exact (mul_le_mul_of_nonneg_left h (add_nonneg zero_le_one ht)).trans_eq (by ring)

theorem bound : ∃ C : ℝ, 0 < C ∧ Estimate C := by
  refine ⟨Real.exp (1 / 2), Real.exp_pos _, ?_⟩
  intro V E _ _ _ u v J A w h hJ hA hw hw' _ f
  exact compare u v hJ hA hw hw' f

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Ray
end
