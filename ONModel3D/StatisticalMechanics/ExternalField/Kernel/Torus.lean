module

public import ONModel3D.StatisticalMechanics.ExternalField.Kernel.Cancel
public import ONModel3D.StatisticalMechanics.ExternalField.Kernel.Closed
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.FieldLimit
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Definition

/-! Periodic states in a fixed field. Every cluster point along a covering
is translation invariant and Gibbs in that field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField

open Filter MeasureTheory
open scoped InnerProductSpace Topology


open QuantumFieldTheory.SpinField.Critical.Activation (fieldState patchTotal integral_patch_cancel
  stationary_fieldState)
open FixedCenter.Large (Covering)

variable {N : ℕ+} {β h : ℝ} {e : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem fieldTilt_unit (e : Fin N) (h : ℝ) (Λ : Finset Site) (σ : SpinConfiguration N) :
    fieldTilt (unit e) h Λ σ = Real.exp (h * patchTotal e Λ σ) := by
  change Real.exp (h * ∑ x ∈ Λ, ⟪EuclideanSpace.single e 1, (σ x).val⟫_ℝ) = _
  simp only [EuclideanSpace.inner_single_left, map_one, one_mul]
  rfl

/-- The quotient maps are eventually injective on every finite set. -/
theorem covering_injOn (c : Covering) (S : Finset Site) :
    ∀ᶠ n in atTop, Set.InjOn (c.map n) (S : Set Site) := by
  classical
  let D := (S ×ˢ S).sup fun q => ∑ k, (q.1 k - q.2 k).natAbs
  filter_upwards [c.fine (D + 1) (Nat.succ_pos _)] with n hn x hx y hy he
  have h0 : c.map n (x - y) = 0 := by rw [map_sub, sub_eq_zero]; exact he
  funext k
  have h2 : (x k - y k).natAbs ≤ D :=
    (Finset.single_le_sum (f := fun k => (x k - y k).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ k)).trans
        (Finset.le_sup (f := fun q : Site × Site => ∑ k, (q.1 k - q.2 k).natAbs)
          (Finset.mem_product.mpr ⟨hx, hy⟩ : (x, y) ∈ S ×ˢ S))
  have h3 : (x - y) k = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd (hn _ h0 k) ?_
    rw [Pi.sub_apply, Int.abs_eq_natAbs]
    exact_mod_cast Nat.lt_succ_of_le h2
  rwa [Pi.sub_apply, sub_eq_zero] at h3

theorem fieldGibbs_of_periodic_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {T : ι → Type} [∀ m, AddCommGroup (T m)] [∀ m, Fintype (T m)] {p : ∀ m, Site →+ T m}
    (hp : ∀ S : Finset Site, ∀ᶠ m in l, Set.InjOn (p m) (S : Set Site))
    (hu : Tendsto (fun m => fieldState β (p m) e h) l (𝓝 ν)) :
    IsTranslationInvariant ν ∧ IsFieldGibbs β (unit e) h ν := by
  refine ⟨(isClosed_translationInvariant N).mem_of_tendsto hu
    (Eventually.of_forall fun m => stationary_fieldState _ _ _ _), ?_⟩
  rw [isFieldGibbs_iff]
  intro Λ
  refine integral_fieldResample_of_cancel (cancel_of_cylinder fun S G => ?_)
  let D : C(SpinConfiguration N, ℝ) :=
    ⟨fun σ => (observe G σ - resample β Λ (observe G) σ) * fieldTilt (unit e) (-h) Λ σ,
      ((observe G).continuous.sub (continuous_resample _ _ _)).mul (fieldTilt _ _ _).continuous⟩
  have hl := ((ProbabilityMeasure.continuous_integral_continuousMap D).tendsto ν).comp hu
  refine tendsto_nhds_unique hl (tendsto_const_nhds.congr' ?_)
  filter_upwards [hp (neighborhood Λ ∪ S)] with m hm
  have hz := integral_patch_cancel e β h hm G
  simp only [← neg_mul, ← fieldTilt_unit] at hz
  exact hz.symm

/-- Cluster points of the periodic states of a covering in a fixed field. -/
theorem fieldGibbs_of_periodic_cluster (c : Covering)
    (hu : MapClusterPt ν atTop fun n => fieldState β (c.map n) e h) :
    IsTranslationInvariant ν ∧ IsFieldGibbs β (unit e) h ν := by
  obtain ⟨U, hU, hu'⟩ := mapClusterPt_iff_ultrafilter.mp hu
  exact fieldGibbs_of_periodic_tendsto (fun S => (covering_injOn c S).filter_mono hU) hu'

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField
end
