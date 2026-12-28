module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Principal
public import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Recenter a stationary arc at a point of the compact fiber over zero.
Local estimates on those arcs then hold on one neighborhood in the real
zero locus, including points where several monomial factors vanish. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference

open Set Filter NormedSpace Metric
open scoped Topology

variable {E H ι J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [Fintype ι]

/-- The compact subboxes lie strictly inside the domains on which
principalization is available. Coordinates are measured at the original
chart centers, not at the point of the fiber used for the arc. -/
structure Cover (J ι : Type*) [Fintype ι] (h : E → H) where
  π : J → (ι → ℝ) → E
  box : J → Set (ι → ℝ)
  compact : ∀ j, IsCompact (box j)
  analytic : ∀ j, AnalyticOnNhd ℝ (π j) (box j)
  chart : ∀ j, ∃ α r K, Residue.Principal (h ∘ π j) α r K ∧ ∀ y ∈ box j, ‖y‖ < r
  cover : ∀ᶠ z in 𝓝 0, h z = 0 → ∃ j, z ∈ π j '' box j

/-- Uniformity in every bounded real direction at one fiber point.
Only stationary directions need to satisfy the estimate. -/
def Along (h : E → H) (π : (ι → ℝ) → E) (a : ι → ℝ) (P : E → Prop) : Prop :=
  ∀ᶠ t : ℝ in 𝓝 0, ∀ v : ι → ℝ, ‖v‖ ≤ 1 →
    (∀ᶠ s : ℝ in 𝓝 0, h (π (a + s • v)) = 0) → P (π (a + t • v))

variable {π : (ι → ℝ) → E} {a : ι → ℝ} {P : E → Prop} {h : E → H}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ H] in
/-- Joint neighborhoods at the unit directions suffice. Compactness
supplies one radius without a nonzero-speed hypothesis. -/
theorem Along.of_local
    (hp : ∀ v : ι → ℝ, ‖v‖ ≤ 1 → ∀ᶠ u in 𝓝 (v, (0 : ℝ)),
      (∀ᶠ s : ℝ in 𝓝 0, h (π (a + s • u.1)) = 0) → P (π (a + u.2 • u.1))) :
    Along h π a P := by
  let S : Set ((ι → ℝ) × ℝ) := {u |
    (∀ᶠ s : ℝ in 𝓝 0, h (π (a + s • u.1)) = 0) → P (π (a + u.2 • u.1))}
  have hs : S ∈ (𝓝ˢ (closedBall (0 : ι → ℝ) 1)) ×ˢ 𝓝 (0 : ℝ) := by
    apply (isCompact_closedBall _ _).mem_nhdsSet_prod_of_forall
    intro v hv
    rw [← nhds_prod_eq]
    exact hp v (by simpa using hv)
  obtain ⟨W, hW, T, hT, hw⟩ := mem_prod_iff.mp hs
  filter_upwards [hT] with t ht
  intro v hv
  exact hw (show (v,t) ∈ W ×ˢ T from
    ⟨subset_of_mem_nhdsSet hW (by simpa using hv), ht⟩)

private theorem norm_direction_le (y : ι → ℝ) : ‖normalize y‖ ≤ 1 := by
  by_cases hy : y = 0
  · simp [hy]
  exact (norm_normalize hy).le

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Near a fixed fiber point a vanishing factor can only come from a
coordinate already zero at that point. The entire line in that coordinate
hyperplane is stationary for small real time. -/
theorem Along.local_zero {α : ι →₀ ℕ} {r K : ℝ}
    (hp : Along h π a P) (hc : Residue.Principal (h ∘ π) α r K) (ha : ‖a‖ < r) :
    ∀ᶠ y in 𝓝 a, h (π y) = 0 → P (π y) := by
  have hcoordinate : ∀ᶠ y in 𝓝 a, ∀ i, y i = 0 → a i = 0 := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : a i = 0
    · exact .of_forall fun _ _ => hi
    filter_upwards [(continuous_apply i).continuousAt.eventually_ne hi] with y hy
    exact fun he => (hy he).elim
  have ht : Tendsto (fun y => ‖y - a‖) (𝓝 a) (𝓝 0) := by
    simpa using (show Continuous (fun y => ‖y - a‖) by fun_prop).tendsto a
  filter_upwards [hcoordinate, ht.eventually hp, continuous_norm.continuousAt.eventually
    (gt_mem_nhds ha)] with y hy ht' hyr
  intro hz
  obtain ⟨i, hi⟩ := Residue.exists_smallest hc.active y
  have hzero : y i = 0 := by
    have hu := hi.power.trans (hc.lower hyr.le)
    rw [Function.comp_apply, hz, norm_zero, mul_zero] at hu
    exact abs_eq_zero.mp (eq_zero_of_pow_eq_zero
      (le_antisymm hu (pow_nonneg (abs_nonneg _) _)))
  let v := normalize (y - a)
  have hv : v i = 0 := by
    simp [v, NormedSpace.normalize, hzero, hy i hzero]
  have hn : Tendsto (fun s : ℝ => ‖a + s • v‖) (𝓝 0) (𝓝 ‖a‖) := by
    simpa using (show Continuous (fun s : ℝ => ‖a + s • v‖) by fun_prop).tendsto 0
  have he : ∀ᶠ s : ℝ in 𝓝 0, h (π (a + s • v)) = 0 := by
    filter_upwards [hn.eventually_le_const ha] with s hs
    obtain ⟨w, hw, _⟩ := hc.unit _ hs
    rw [Function.comp_apply, Residue.mono, Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp [hy i hzero, hv, hi.1.ne']), zero_smul] at hw
    exact hw
  simpa only [v, norm_smul_normalize, add_sub_cancel] using ht' v (norm_direction_le _) he

theorem Cover.arc_analytic (C : Cover J ι h) (j : J) (ha : a ∈ C.box j) (v : ι → ℝ) :
    AnalyticAt ℝ (fun s : ℝ => C.π j (a + s • v)) 0 := by
  have hg : AnalyticAt ℝ (fun s : ℝ => a + s • v) 0 :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  exact (C.analytic j a ha).comp_of_eq hg (by simp)

/-- Push the local estimates through the compact boxes. A sequence of bad
lifts would accumulate at a bad fiber point in one fixed box. -/
theorem Cover.near_zero [Finite J] (C : Cover J ι h)
    (hp : ∀ j, ∀ a ∈ C.box j, C.π j a = 0 → Along h (C.π j) a P) :
    ∀ᶠ z in 𝓝 0, h z = 0 → P z := by
  have hall : ∀ᶠ z in 𝓝 0, ∀ j, z ∈ C.π j '' C.box j → h z = 0 → P z := by
    refine eventually_all.mpr fun j => ?_
    let B := {y | y ∈ C.box j ∧ h (C.π j y) = 0 ∧ ¬ P (C.π j y)}
    have hb : closure B ⊆ C.box j := closure_minimal (fun _ hy => hy.1) (C.compact j).isClosed
    have hc := ((C.compact j).of_isClosed_subset isClosed_closure hb).image_of_continuousOn
      ((C.analytic j).continuousOn.mono hb)
    have h0 : (0:E) ∉ C.π j '' closure B := by
      rintro ⟨a, ha, hz⟩
      obtain ⟨_, _, _, hh, hr⟩ := C.chart j
      have hl := (hp j a (hb ha) hz).local_zero hh (hr a (hb ha))
      obtain ⟨y, hy, hh'⟩ := ((mem_closure_iff_frequently.mp ha).and_eventually hl).exists
      exact hy.2.2 (hh' hy.2.1)
    filter_upwards [hc.isClosed.isOpen_compl.mem_nhds h0] with z hz
    rintro ⟨y, hy, rfl⟩ he
    by_contra hn
    exact hz ⟨y, subset_closure ⟨hy, he, hn⟩, rfl⟩
  filter_upwards [C.cover, hall] with z hz hs
  intro he
  obtain ⟨j, hj⟩ := hz he
  exact hs j hj he

omit [NormedSpace ℝ H] in
/-- When the residual vanishes identically, use straight lines in the
original parameter space. -/
theorem near_zero_of_flat {g : (ι → ℝ) → H} {R : (ι → ℝ) → Prop}
    (hg : ∀ᶠ y in 𝓝 0, g y = 0) (hp : Along g id 0 R) : ∀ᶠ y in 𝓝 0, R y := by
  have ht : Tendsto (fun y : ι → ℝ => ‖y‖) (𝓝 0) (𝓝 0) := by
    simpa using continuous_norm.tendsto (0 : ι → ℝ)
  filter_upwards [ht.eventually hp] with y hy
  have hv : Tendsto (fun s : ℝ => (0 : ι → ℝ) + s • normalize y) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun s : ℝ => s • normalize y) by fun_prop).tendsto 0
  simpa using hy (normalize y) (norm_direction_le y) (hv.eventually hg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference
