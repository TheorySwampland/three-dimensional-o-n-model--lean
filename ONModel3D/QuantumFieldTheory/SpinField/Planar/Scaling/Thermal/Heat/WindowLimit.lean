module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Compact

/-! Smear a separated point limit at fixed physical radii. The grid
envelope is independent of the magnetic normalization. Its four factors
are the original unscaled Schwartz windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Kernel

open Critical Collision Filter MeasureTheory QFTInfra.Foundation Set
open Infrared (Dipole Cubic dipoleCov)
open scoped Topology

def envelope (H : Dipole) (u : Position) : ℝ :=
  gridBound H.1 u.1 * gridBound H.2 u.2

def full (H A : Dipole) (u : Shape) : ℝ :=
  envelope H u.1 * envelope A u.2

theorem integrable_envelope (H : Dipole) : Integrable (envelope H) :=
  (integrable_gridBound H.1).mul_prod (integrable_gridBound H.2)

theorem integrable_full (H A : Dipole) : Integrable (full H A) :=
  (integrable_envelope H).mul_prod (integrable_envelope A)

theorem test_le {b : Spacing} (hb : b.val ≤ 1) (H : Dipole) (u : Position) :
    |test b H u| ≤ envelope H u := by
  rw [test, abs_mul]
  exact mul_le_mul (rounded_le _ hb _) (rounded_le _ hb _) (abs_nonneg _)
    ((abs_nonneg _).trans (rounded_le _ hb _))

theorem density_le {a r s : Spacing} (hr : (mesh a r).val ≤ 1) (hs : (mesh a s).val ≤ 1)
    (H A : Dipole) (u : Shape) : |density H A a r s u| ≤ full H A u := by
  rw [density, abs_mul]
  exact mul_le_mul (test_le hr _ _) (test_le hs _ _) (abs_nonneg _)
    ((abs_nonneg _).trans (test_le hr _ _))

variable {ν : ℕ → State} {z : UnitFn} {a : ℕ → Spacing} {r s : Spacing}
  {H A : Dipole} {γ : Cubic} {L : Shape → ℝ}

theorem mesh_zero (ha : Vanishing a) (r : Spacing) :
    Vanishing (fun n => mesh (a n) r) := by
  have ht := (show Tendsto (fun n => (a n).val) atTop (𝓝 0) from ha).div_const r.val
  rw [zero_div] at ht
  exact ht

theorem mesh_small (ha : Vanishing a) (r : Spacing) :
    ∀ᶠ n in atTop, (mesh (a n) r).val ≤ 1 :=
  (show Tendsto (fun n => (mesh (a n) r).val) atTop (𝓝 0) from mesh_zero ha r).eventually_le_const
    zero_lt_one

theorem mesh_tendsto (ha : Vanishing a) (r : Spacing) (x : Point 2) :
    Tendsto (fun n => rounded (mesh (a n) r) x) atTop (𝓝 x) :=
  tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun n => rounded_dist (mesh (a n) r) x) (mesh_zero ha r))

theorem round_tendsto (ha : Vanishing a) (r s : Spacing) (u : Shape) :
    Tendsto (fun n => round (a n) r s u) atTop (𝓝 u) :=
  ((mesh_tendsto ha r u.1.1).prodMk_nhds (mesh_tendsto ha r u.1.2)).prodMk_nhds
    ((mesh_tendsto ha s u.2.1).prodMk_nhds (mesh_tendsto ha s u.2.2))

theorem test_tendsto (ha : Vanishing a) (r : Spacing) (H : Dipole) (x : Position) :
    Tendsto (fun n => test (mesh (a n) r) H x) atTop (𝓝 (H.1 x.1 * H.2 x.2)) := by
  unfold test
  exact ((H.1.continuous.tendsto x.1).comp (mesh_tendsto ha r x.1)).mul
    ((H.2.continuous.tendsto x.2).comp (mesh_tendsto ha r x.2))

theorem density_tendsto (ha : Vanishing a) (r s : Spacing) (H A : Dipole) (γ : Cubic)
    (u : Shape) :
    Tendsto (fun n => density (H.rotate γ) A (a n) r s u) atTop (𝓝 (weight H A γ u)) :=
  (test_tendsto ha r (H.rotate γ) u.1).mul (test_tendsto ha s A u.2)

theorem PointLimit.weighted (h : PointLimit ν z a r s (H.rotate γ) A L)
    (hk : IsCompact (region (H.rotate γ) A)) (ha : Vanishing a) (u : Shape) :
    Tendsto (fun n => density (H.rotate γ) A (a n) r s u * value (ν n) z (a n) r s u)
      atTop (𝓝 (weight H A γ u * L u)) := by
  by_cases hu : u ∈ region (H.rotate γ) A
  · have ht : Tendsto (fun n : ℕ => (n,u)) atTop (atTop ×ˢ 𝓝 u) :=
      tendsto_id.prodMk tendsto_const_nhds
    have hv : Tendsto (fun n => value (ν n) z (a n) r s u) atTop (𝓝 (L u)) := by
      simpa only [Function.comp_def] using (h u hu).comp ht
    exact (density_tendsto ha r s H A γ u).mul hv
  have hz : weight H A γ u = 0 := by
    by_contra he
    exact hu ⟨⟨subset_tsupport _ (left_ne_zero_of_mul (left_ne_zero_of_mul he)),
      subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_mul he))⟩,
      ⟨subset_tsupport _ (left_ne_zero_of_mul (right_ne_zero_of_mul he)),
      subset_tsupport _ (right_ne_zero_of_mul (right_ne_zero_of_mul he))⟩⟩
  rw [hz, zero_mul]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(round_tendsto ha r s u).eventually (hk.isClosed.isOpen_compl.mem_nhds hu)]
    with n hn
  have he : density (H.rotate γ) A (a n) r s u = 0 := by
    by_contra hh
    exact hn (round_mem hh)
  simp only [he, zero_mul]

theorem PointLimit.formula (h : PointLimit ν z a r s (H.rotate γ) A L)
    (hk : IsCompact (region (H.rotate γ) A)) (ha : Vanishing a)
    {S : LatticeFamily} (hS : IsRawField S) {P : FieldLaw 2}
    (hp : HasFieldLimit atTop (fun n => law (ν n) S z (a n)) P) :
    dipoleCov P ((H.rotate γ).scale r.val) (A.scale s.val) =
      ∫ u, weight H A γ u * L u := by
  obtain ⟨C, hc, hn⟩ := h.bound hk
  have hi := (integrable_full (H.rotate γ) A).mul_const C
  let f (n : ℕ) (u : Shape) := density (H.rotate γ) A (a n) r s u * value (ν n) z (a n) r s u
  have hm : ∀ᶠ n in atTop, AEStronglyMeasurable (f n) volume := by
    filter_upwards [mesh_small ha r, mesh_small ha s] with n hr hs
    exact ((integrable_test hr (H.rotate γ)).mul_prod (integrable_test hs A)).1.mul
      (measurable_value (ν n) z (a n) r s).aestronglyMeasurable
  have hb : ∀ᶠ n in atTop, ∀ᵐ u, ‖f n u‖ ≤ full (H.rotate γ) A u * C := by
    filter_upwards [mesh_small ha r, mesh_small ha s, hn] with n hr hs hu
    refine Eventually.of_forall fun u => ?_
    unfold f
    rw [Real.norm_eq_abs, abs_mul]
    have ht := density_le hr hs (H.rotate γ) A u
    by_cases hd : density (H.rotate γ) A (a n) r s u = 0
    · have h₀ := (abs_nonneg _).trans ht
      rw [hd, abs_zero, zero_mul]
      exact mul_nonneg h₀ hc
    exact mul_le_mul ht (hu u hd) (abs_nonneg _) ((abs_nonneg _).trans ht)
  have hv : Tendsto (fun n => ∫ u, f n u) atTop (𝓝 (∫ u, weight H A γ u * L u)) :=
    tendsto_integral_filter_of_dominated_convergence _ hm hb hi
      (Eventually.of_forall (h.weighted hk ha))
  refine tendsto_nhds_unique (Infrared.tendsto_dipoleCov hp _ _) (hv.congr' ?_)
  filter_upwards [mesh_small ha r, mesh_small ha s] with n hr hs
  exact (lattice (ν n) hS z hr hs (H.rotate γ) A).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Kernel
