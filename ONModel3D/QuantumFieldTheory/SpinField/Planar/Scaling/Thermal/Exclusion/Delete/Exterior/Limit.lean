module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Stability
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Remote

/-! Compactness of the actual mixed pairings. The coarse prediction
bound gives an ultralimit even for varying lattice probes. A stable
preparation then gives the same point limit along all widths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open Filter MeasureTheory StatisticalMechanics
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Source (density)
open Wall (vacuum)
open scoped Topology

variable {ι κ : Type*} {l : Filter ι} {m : Filter κ} {N : ι → ℕ}
  {V : ℝ → κ → ι → Wall.Observable} {d C L s : ℝ}
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Gap
variable {k t : ℕ} {X Z : Observable} {y M : ℝ}
variable {p : ℝ → κ → ι → Site} {X : ι → Observable} {y : ℝ}
  {u : Ultrafilter ι} {v : Ultrafilter κ}
open Stress.Fixed (prediction_smul)

theorem Remote.rough (h : Remote l m N V p d C) (ht : Current.BoundedTwist)
    (hd : 0 ≤ d) (hn : Tendsto N l atTop) :
    ∃ B > (0 : ℝ), ∀ s : ℝ, 0 < s → ∀ X : ι → Observable,
      (∀ᶠ j in l, UnitWall ⌊s * N j⌋₊ (X j)) → ∀ y : ℝ, 32 * s ≤ y →
      ∀ᶠ z in m.curry l, |pairing X V y z| ≤ B * s ^ (-d) := by
  obtain ⟨D,hD,hp⟩ := Detection.Positive.full (N := N) (l := l) ht hd h.positive
  obtain ⟨B,hB,hb⟩ := two ht
  refine ⟨B * D,mul_pos hB hD,?_⟩
  intro s hs X hx y hy
  have hy' : 0 < y := by linarith
  refine eventually_curry_iff.mpr ?_
  filter_upwards [h.prepare y hy' (s/16) (by positivity),eventually_curry_iff.mp
    (h.place_lower hn hy')] with ε hε hc
  obtain ⟨a,Z,ha,ha',hZ,he⟩ := hε
  have hf := hp ha (show 16 * a ≤ s by linarith) hn hZ
  filter_upwards [hf,he,hc,hx,hn.eventually (eventually_gt_atTop 0),
    ((tendsto_nat_floor_mul_atTop _ hs).comp hn).eventually (eventually_ge_atTop 2)] with
    j hj he' hc' hx' hn' hk
  have hu : 16 * (⌊s * N j⌋₊ : ℝ) < ‖p y ε j‖ := by
    have hl := Nat.floor_le (show 0 ≤ s * N j by positivity)
    have hv := mul_lt_mul_of_pos_right (show 16 * s < 3 / 4 * y by linarith)
      (show 0 < (N j : ℝ) by positivity)
    linarith only [hl,hv,hc']
  let U : Observable := a ^ (-d) • ⇑(Z j)
  have hh : IsBoundedObservable U := (IsBoundedObservable.of_continuous (Z j).continuous).smul _
  have hl : DependsOn U (box ⌊s * N j⌋₊ : Set Site) :=
    fun _ _ he => congrArg (a ^ (-d) * ·) (hj.1 he)
  have hn'' : prediction U ⌊s * N j⌋₊ ≤ D * s ^ (-d) := by
    rw [show U = a ^ (-d) • ⇑(Z j) from rfl,prediction_smul,
      abs_of_pos (Real.rpow_pos_of_pos ha _)]
    refine (mul_le_mul_of_nonneg_left hj.2 (by positivity)).trans_eq ?_
    rw [Real.div_rpow ha.le hs.le,Real.rpow_neg ha.le,Real.rpow_neg hs.le]
    field_simp
  have hh' : pairing X V y (ε,j) = ∫ σ, X j σ * U (shift (p y ε j) σ) ∂vacuum := by
    refine integral_congr_ae (.of_forall fun σ => congrArg (X j σ * ·) (he' σ))
  rw [hh',mul_assoc B]
  exact (hb hk hu hx' hh hl).trans (mul_le_mul_of_nonneg_left hn'' hB.le)

def mixed (l : Filter ι) (m : Filter κ) (X : ι → Observable)
    (V : ℝ → κ → ι → Wall.Observable) (y : ℝ) : ℝ :=
  limUnder (m.curry l) (pairing X V y)

private theorem ultra (u : Ultrafilter ι) (v : Ultrafilter κ) {f : κ × ι → ℝ}
    {D : ℝ} (h : ∀ᶠ z in (v : Filter κ).curry ↑u, |f z| ≤ D) :
    Tendsto f ((v : Filter κ).curry ↑u) (𝓝 (limUnder ((v : Filter κ).curry ↑u) f)) := by
  let U := v.bind fun ε => u.map (Prod.mk ε)
  have hm : Set.Icc (-D) D ∈ U.map f := by
    apply Ultrafilter.mem_map.mpr
    change ∀ᶠ z in (v : Filter κ).curry ↑u, f z ∈ Set.Icc (-D) D
    exact h.mono fun _ hz => abs_le.mp hz
  obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  exact tendsto_nhds_limUnder ⟨x,hx⟩

theorem Remote.ultralimit (h : Remote ↑u ↑v N V p d C)
    (ht : Current.BoundedTwist) (hd : 0 ≤ d) (hn : Tendsto N ↑u atTop)
    (hs : 0 < s) (hx : Probe ↑u N s X) (hy : 32 * s ≤ y) :
    Tendsto (pairing X V y) ((v : Filter κ).curry ↑u) (𝓝 (mixed ↑u ↑v X V y)) := by
  obtain ⟨B,_,hb⟩ := h.rough ht hd hn
  have he := hx.external hs hn (show 2 * s < y by linarith)
    (h.support ht hd hn y (by linarith))
  apply ultra u v (D := B * s ^ (-d))
  filter_upwards [hb s hs _ (hx.project hs hn) y hy,he] with z hz he'
  rwa [← he']

theorem Stable.transfer (h : Stable l m N V d s y) (hy : 0 < y)
    (hx : ∀ᶠ j in l, UnitWall ⌊s * N j⌋₊ (X j)) {m' : Filter κ} [m'.NeBot] (hm : m' ≤ m)
    {x : ℝ} (ht : Tendsto (pairing X V y) (m'.curry l) (𝓝 x)) :
    Tendsto (pairing X V y) (m.curry l) (𝓝 x) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => eventually_curry_iff.mpr ?_
  have hδ' := half_pos hδ
  have ha := Real.rpow_pos_of_pos hy (2 * d)
  filter_upwards [h _ (mul_pos ha hδ')] with ε hε
  obtain ⟨ε',hz,he⟩ := ((hε.filter_mono hm).and
    (eventually_curry_iff.mp (Metric.tendsto_nhds.mp ht _ hδ'))).exists
  filter_upwards [hz,he,hx] with j hj hj' hX
  refine lt_of_le_of_lt (dist_triangle _ (pairing X V y (ε',j)) _) ?_
  have hu := hj _ hX
  unfold evaluate at hu
  rw [← mul_sub,abs_mul,abs_of_pos ha] at hu
  have hv : dist (pairing X V y (ε,j)) (pairing X V y (ε',j)) ≤ δ / 2 := by
    rw [Real.dist_eq]
    exact (mul_le_mul_iff_right₀ ha).mp hu
  exact (add_lt_add_of_le_of_lt hv hj').trans_eq (add_halves _)

theorem Remote.limit [m.NeBot] (h : Remote ↑u m N V p d C)
    (ht : Current.BoundedTwist) (hd : 0 ≤ d) (hn : Tendsto N ↑u atTop)
    (hs : 0 < s) (hx : Probe ↑u N s X) (hy : 32 * s ≤ y)
    (hw : Stable ↑u m N V d s y) :
    Tendsto (pairing X V y) (m.curry ↑u) (𝓝 (mixed ↑u m X V y)) := by
  have hy' : 0 < y := by linarith
  obtain ⟨B,_,hb⟩ := h.rough ht hd hn
  have hu := hx.project hs hn
  have he := hx.external hs hn (show 2 * s < y by linarith) (h.support ht hd hn y hy')
  have hf := ultra u (Ultrafilter.of m) (f := pairing (project s N X) V y) (D := B * s ^ (-d))
    (eventually_curry_iff.mpr ((eventually_curry_iff.mp (hb s hs _ hu y hy)).filter_mono
      (Ultrafilter.of_le _)))
  exact tendsto_nhds_limUnder ⟨_,(hw.transfer hy' hu (Ultrafilter.of_le m) hf).congr' he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
end
