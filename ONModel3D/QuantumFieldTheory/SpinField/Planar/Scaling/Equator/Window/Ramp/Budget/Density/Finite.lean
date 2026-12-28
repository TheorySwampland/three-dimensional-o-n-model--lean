module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Cover

/-! Transfer finite-volume product domination to the limiting state.
Strict positivity makes the comparison uniform in the fixed window.
The two reference densities can be kept from a single sufficiently
large box, with any prescribed positive increase in the exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget

open MeasureTheory Filter StatisticalMechanics NonGaussian
open LayerBridge.Exterior (read)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {V W : Finset Site}
    {C ε b : ℝ} {p : ℕ}

private theorem window_comparison (U : Finset Site) (f : C(Pattern 2 U, ℝ))
    (hf : ∀ x, 0 < f x) (hε : 0 < ε) :
    ∀ᶠ g in 𝓝 f, ∀ x, f x ≤ Real.exp ε * g x := by
  let S := {z : C(Pattern 2 U, ℝ) × Pattern 2 U | f z.2 < Real.exp ε * z.1 z.2}
  have hs : IsOpen S := isOpen_lt (f.continuous.comp continuous_snd)
    (continuous_const.mul (continuous_fst.eval continuous_snd))
  have hi : {f} ×ˢ Set.univ ⊆ S := by
    rintro ⟨g, x⟩ ⟨hg, _⟩
    change g = f at hg
    subst g
    exact lt_mul_of_one_lt_left (hf x) (Real.one_lt_exp_iff.mpr hε)
  obtain ⟨A, B, hA, _, ha, hb, hab⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hs hi
  filter_upwards [hA.mem_nhds (ha (Set.mem_singleton f))] with g hg x
  exact (show f x < Real.exp ε * g x from
    hab (show (g, x) ∈ A ×ˢ B from ⟨hg, hb (Set.mem_univ _)⟩)).le

theorem eventually_actual_le (ν : ProbabilityMeasure (SpinConfiguration 2))
    (U : Finset Site) (hε : 0 < ε) :
    ∀ᶠ μ in 𝓝 ν, ∀ σ, actual ν U σ ≤ Real.exp ε * actual μ U σ := by
  have ht := ((windowDensity 2 U).continuous.tendsto (betaChi, ν)).comp
    (tendsto_const_nhds.prodMk_nhds tendsto_id)
  have hu := window_comparison U _ (windowDensity_pos betaChi ν) hε
  exact (ht.eventually hu).mono fun _ h σ => h (read U σ)

theorem Split.of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {u : ι → ProbabilityMeasure (SpinConfiguration 2)} (hu : Tendsto u l (𝓝 ν))
    (hs : ∀ᶠ i in l, Nonempty (Split (u i) V W b)) (hε : 0 < ε) :
    Nonempty (Split ν V W (b + ε)) := by
  obtain ⟨i, ⟨s⟩, hi⟩ :=
    (hs.and (hu.eventually (eventually_actual_le ν (V ∪ W) hε))).exists
  refine ⟨s.first, s.second, fun σ => (hi σ).trans ?_⟩
  refine (mul_le_mul_of_nonneg_left (s.upper σ) (Real.exp_pos ε).le).trans_eq ?_
  rw [Real.exp_add]
  ac_rfl

theorem FiniteCover.cover_add (hc : FiniteCover C p) (hν : IsFreeBoundaryState betaChi ν)
    (hε : 0 < ε) : Cover ν (C + ε) p := by
  intro r hr c V W h hh hu hw hv
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphereLaw 2)
  have ht := (isFreeBoundaryState_iff_tendsto betaChi ν (fun _ _ => s)).mp hν
  rw [add_mul]
  refine Split.of_tendsto ht ?_ (by positivity)
  filter_upwards [eventually_subset_box (neighborhood (V ∪ W))] with n hn
  exact hc r hr c V W (box n) (fun _ => s) h hh hu hw hv hn

theorem FiniteCover.cover (hc : FiniteCover C p) (hν : IsFreeBoundaryState betaChi ν) :
    Cover ν (C + 1) p :=
  hc.cover_add hν zero_lt_one

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget
end
