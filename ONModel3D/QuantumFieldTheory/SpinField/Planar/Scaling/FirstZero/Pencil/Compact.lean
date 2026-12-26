module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Cluster.Basic
import Mathlib.Topology.MetricSpace.Algebra

/-! Bounded covariance with the negative window supplies one common
factorial bound. Taking each coefficient along the same ultrafilter
preserves the radial row and all derivatives of the marked response. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil

open Critical Collision Filter
open scoped Topology

variable {ι : Type*} {L : Filter ι} {μ : FieldLaw 2} {A : Source} {f : ι → RealTest} {c : Data}

private theorem bounded (hm : RegularLaw μ) (ha : Valid A) (hf : ∀ᶠ i in L, Window (f i))
    {C : ℝ} (hb : ∀ᶠ i in L, price μ (f i) (A 1) ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in L, Bound (coeff μ A (f i)) B := by
  refine ⟨max (price μ (A 0) (A 1)) C, (norm_nonneg _).trans (le_max_left ..), ?_⟩
  filter_upwards [hf, hb] with i hi hC
  exact coeff_bound hm ha hi (le_max_left ..) (hC.trans (le_max_right ..))

theorem tracks (U : Ultrafilter ι) (hm : RegularLaw μ) (ha : Valid A)
    (hf : ∀ᶠ i in (U : Filter ι), Window (f i)) {C : ℝ}
    (hb : ∀ᶠ i in (U : Filter ι), price μ (f i) (A 1) ≤ C) :
    ∃ c, Tracks (U : Filter ι) μ A f c := by
  obtain ⟨B, _, hB⟩ := bounded hm ha hf hb
  refine ⟨fun j k => limUnder (U : Filter ι) (fun i => coeff μ A (f i) j k), fun j k => ?_⟩
  exact Cloud.tendsto_limUnder_of_bounded ⟨_, hB.mono fun _ hi => hi j k⟩

variable [L.NeBot]

theorem Tracks.value_tendsto (ht : Tracks L μ A f c) (hm : RegularLaw μ) (ha : Valid A)
    (hf : ∀ᶠ i in L, Window (f i)) {C : ℝ} (hb : ∀ᶠ i in L, price μ (f i) (A 1) ≤ C) :
    TendstoLocallyUniformly (fun i => value (coeff μ A (f i))) (value c) L := by
  obtain ⟨B, hB, h⟩ := bounded hm ha hf hb
  exact Pencil.value_tendsto hB h ht

theorem Tracks.row_zero (ht : Tracks L μ A f c) : row c 0 = series μ A := by
  have he (j : ℕ) : c j 0 = coefficient μ A j := by
    apply tendsto_nhds_unique (ht j 0)
    simp [coeff, word, coefficient, sq]
  funext w
  simp only [row, series, he]

omit [L.NeBot] in
private theorem derivative_limit {F : ι → ℂ → ℂ} {g : ℂ → ℂ}
    (hf : ∀ᶠ i in L, Differentiable ℂ (F i)) (ht : TendstoLocallyUniformly F g L) (m : ℕ) :
    TendstoLocallyUniformlyOn (fun i => iteratedDeriv m (F i)) (iteratedDeriv m g) L Set.univ := by
  induction m with
  | zero => simpa only [iteratedDeriv_zero, tendstoLocallyUniformlyOn_univ] using ht
  | succ m ih =>
    simp only [iteratedDeriv_succ]
    refine ih.deriv (hf.mono fun i hi => ?_) isOpen_univ
    exact ((hi.contDiff (n := ⊤)).differentiable_iteratedDeriv m (by simp)).differentiableOn

theorem Tracks.slope_tendsto (ht : Tracks L μ A f c) (hm : RegularLaw μ) (ha : Valid A)
    (hf : ∀ᶠ i in L, Window (f i)) {C : ℝ} (hb : ∀ᶠ i in L, price μ (f i) (A 1) ≤ C)
    (m : ℕ) (z : ℂ) : Tendsto (fun i => slope μ A m z (f i)) L
      (𝓝 (iteratedDeriv m (fun w => w * row c 1 w) z)) := by
  obtain ⟨B, hB, h⟩ := bounded hm ha hf hb
  have hr := row_tendsto hB h ht 1
  have hd := h.mono fun _ hi => hi.row_entire hB 1
  have hid : TendstoLocallyUniformly (fun _ : ι => (id : ℂ → ℂ)) id L := by
    refine tendstoLocallyUniformly_iff_forall_tendsto.mpr fun w => ?_
    exact (tendsto_snd.prodMk_nhds tendsto_snd).mono_right (nhds_le_uniformity w)
  have hu := hid.mul₀ hr continuous_id (hr.continuous (hd.mono fun _ hi => hi.continuous).frequently)
  exact (derivative_limit (hd.mono fun _ hi => differentiable_id.mul hi) hu m).tendsto_at
    (Set.mem_univ z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil
