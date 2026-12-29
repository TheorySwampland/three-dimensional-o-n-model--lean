module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Fresh

/-! Each free point has an entire neighborhood in which any
integer representative may be used as a fresh stress location.
In particular the continuum field is continuous there. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Experiment

open Filter QFTInfra.Foundation
open scoped Topology
open Stress.Fixed.Gap.Report renaming Test → TestBound

variable {ι : Type*} {l : Filter ι} {U : Ultrafilter ι} {Z : Experiment ι}
    {A B C : ℝ} {p d : ℕ} {s : Marks} {t : ℝ} {v : Point 2}

theorem Fits.cavity (h : Z.Fits l p d A B C) (hd : Distinct s) (hi : Within shell s)
    (ht : Z.RegularTime t) (hv : v ∈ Z.free s t) :
    ∃ r > (0:ℝ), r ≤ 1 ∧ ∀ᶠ i in l, ∀ y : Site, dist (scale (Z.N i) y) v < r →
      Walk.Clear (Z.N i) r (Z.W i) (Fin.cons y (Z.centers s t i) : Fin (s.length+2+1) → Site) := by
  obtain ⟨b,hb,hb',he⟩ := h.clear hd hi ht.1 ht.2
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ (fun j => dist v (Z.site s t j))
    Finset.univ_nonempty
  have hg := dist_pos.mpr (show v ≠ Z.site s t k from fun h' => hv.2 ⟨k,h'.symm⟩)
  let r := min b (min Z.unit (dist v (Z.site s t k)/100))
  have hu := h.positive
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ b := min_le_left ..
  have hr₁ : r ≤ Z.unit := (min_le_right ..).trans (min_le_left ..)
  have hr₂ : r ≤ dist v (Z.site s t k)/100 := (min_le_right ..).trans (min_le_right ..)
  refine ⟨r,hr,hr'.trans hb',?_⟩
  filter_upwards [he,h.away,h.grows.eventually (eventually_gt_atTop 0),
    eventually_all.mpr (fun j => (h.placed s t j).eventually (Metric.ball_mem_nhds _ hr))]
    with i hc hw hn hq y hy
  have hN : 0 < (Z.N i:ℝ) := Nat.cast_pos.mpr hn
  apply clear_cons hc hr'
  · intro j
    rw [← mul_assoc,← lt_div_iff₀ hN]
    refine lt_of_lt_of_le ?_ (scale_dist ..)
    have hz := Metric.mem_ball.mp (hq j)
    linarith only [hr₂,hk j (Finset.mem_univ _),hr,hy,hz,
      dist_triangle v (scale (Z.N i) y) (Z.site s t j),dist_comm v (scale (Z.N i) y),
      dist_triangle (scale (Z.N i) y) (scale (Z.N i) (Z.centers s t i j)) (Z.site s t j)]
  apply hw.mono
  intro a ha
  change 3*(r*Z.N i) ≤ dist a y
  rw [← mul_assoc,← le_div_iff₀ hN]
  refine le_trans ?_ (scale_dist ..)
  linarith only [hu,hr₁,ha.1,hy,Metric.mem_ball.mp hv.1,
    dist_triangle (scale (Z.N i) a) (scale (Z.N i) y) Z.origin,
    dist_triangle (scale (Z.N i) y) v Z.origin]

theorem Fits.inlet_clear (h : Z.Fits l p d A B C) (hd : Distinct s) (hi : Within shell s)
    (ht : Z.RegularTime t) (hv : v ∈ Z.free s t) :
    ∃ r > (0:ℝ), r ≤ 1 ∧ ∀ᶠ i in l, Walk.Clear (Z.N i) r (Z.W i) (Z.inlet s t v i) := by
  obtain ⟨r,hr,hu,he⟩ := h.cavity hd hi ht hv
  refine ⟨r,hr,hu,?_⟩
  filter_upwards [he,(scale_grid h.grows v).eventually (Metric.ball_mem_nhds _ hr)] with i h₁ h₂
  exact h₁ _ (Metric.mem_ball.mp h₂)

theorem Fits.field_limit (h : Z.Fits (U : Filter ι) p d A B C)
    (hb : Current.BoundedTwist) (hw : ∀ i, TestBound (Z.W i) 1)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hd : Distinct s) (hi : Within shell s) (ht : Z.RegularTime t)
    (j : Fin 3) (hv : v ∈ Z.free s t) :
    Tendsto (fun i => value (Z.W i) (Z.inlet s t v i) (Z.fresh s j i))
      (U : Filter ι) (𝓝 (Z.field U s t j v)) := by
  obtain ⟨r,hr,hu,hv'⟩ := h.inlet_clear hd hi ht hv
  exact value_limit hb h.grows hw (h.fresh_price hA hB hC s j) hr hu hv'

theorem Fits.field_continuous (h : Z.Fits (U : Filter ι) p d A B C)
    (hb : Current.BoundedTwist) (hw : ∀ i, TestBound (Z.W i) 1)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hd : Distinct s) (hi : Within shell s) (ht : Z.RegularTime t) (j : Fin 3) :
    ContinuousOn (Z.field U s t j) (Z.free s t) := by
  intro v hv
  obtain ⟨r,hr,hu,hv'⟩ := h.inlet_clear hd hi ht hv
  apply ContinuousAt.continuousWithinAt
  refine continuous_value (z := Z.inlet s t) (p := fun y => (Fin.cons y (Z.site s t) : Fin (s.length+2+1) → Point 2))
    hb h.grows hw (h.fresh_price hA hB hC s j) hr hu hv' ?_
    (.of_forall fun y => h.inlet_limit s t y) ?_
  · intro k
    cases k using Fin.cases with
    | zero => exact continuousAt_id
    | succ k =>
      simp only [Fin.cons_succ]
      exact continuousAt_const
  filter_upwards [(Z.open_free s t).eventually_mem hv] with y hy
  exact h.field_limit hb hw hA hB hC hd hi ht j hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Experiment
