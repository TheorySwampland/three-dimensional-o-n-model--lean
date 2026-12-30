module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast.Quadrature
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Projection.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit.Point.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.PointVector

/-! Compare fixed-width lattice stress readings with magnetic point data by first holding each bump fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Smear

open Critical Filter MeasureTheory QFTInfra.Foundation
open Critical.Rotation (probes probes_bump radius_pos radius_tendsto)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress (position)
open Root (entry relative)
open Root.Gaussian (Design)
open Root.Gaussian.Work (move entry_move continuous_move)
open Root.Forecast (quadrature_tensor)
open Reheat.Integral (tests)
open Collision (cell rounded)
open scoped Topology InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Length.Band}
    {n j : ℕ} {l : Fin n → Fin 2} {f : Fin n → RealTest} {y : Config 2 n} {x : Point 2}
    {u : ℕ → Site} {i t : Fin 3} {V : ℝ} {d : Design}

theorem uniform (h : Reheat.Realization S b a z Q)
    (hu : Tendsto (fun k => position (a k) (u k)) atTop (𝓝 x))
    (hV : d.Level S Q 1 one_pos j l (relative y x) i t V) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ᶠ k in atTop, ∀ w : Fin n → Site, dist (position (a k) ∘ w) y < δ →
      |entry (b k) (z k) (move (u k) (d.column (b k) (a k) j i t)) l w - V| ≤ ε := by
  by_contra! hbad
  have hm (m : ℕ) : ∃ k ≥ m, ∃ w : Fin n → Site,
      dist (position (a k) ∘ w) y < Rotation.radius m ∧
      ε < |entry (b k) (z k) (move (u k) (d.column (b k) (a k) j i t)) l w - V| := by
    obtain ⟨k,hk,hm⟩ := ((hbad _ (radius_pos m)).and_eventually (eventually_ge_atTop m)).exists
    exact ⟨k,hm,hk⟩
  choose k hk w hw he using hm
  have hk' := tendsto_atTop_mono hk tendsto_id
  have hv : Tendsto (fun m => position (a (k m)) ∘ w m) atTop (𝓝 y) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun m => (hw m).le) radius_tendsto)
  let p := a ∘ k
  let v m := fun i => w m i - u (k m)
  have hs : Tendsto (fun m => position (p m) ∘ v m) atTop (𝓝 (relative y x)) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    refine ((tendsto_pi_nhds.mp hv i).sub (hu.comp hk')).congr fun m => ?_
    funext t
    simp only [p,v,position,Function.comp_apply,Pi.sub_apply,Int.cast_sub,mul_sub]
  have hz (q : Spacing) : zoomMesh 1 one_pos q = q := Subtype.ext (by simp [zoomMesh,Dilation.mesh])
  have hp := Infrared.Transit.Grid.subsequence h hk'
  have hp' : Reheat.Realization S (b ∘ k) (zoomMesh 1 one_pos ∘ p) (z ∘ k) Q := by
    rwa [show zoomMesh 1 one_pos ∘ p = p from funext fun _ => hz _]
  have hlim := hV (b ∘ k) p (z ∘ k) v hp' (by simp only [hz]; exact hs)
  simp only [hz] at hlim
  obtain ⟨m,hm⟩ := (Metric.tendsto_nhds.mp hlim ε hε).exists
  have hh := he m
  rw [entry_move] at hh
  rw [Real.dist_eq] at hm
  exact hh.not_ge hm.le

theorem mass (ha : Vanishing a) (y : Config 2 n) (r : ℕ) :
    Tendsto (fun k => ∫ v, tests (a k) (probes y r) v) atTop (𝓝 1) := by
  have ht (i : Fin n) : Tendsto (fun k => ∫ x, probes y r i (rounded (a k) x)) atTop (𝓝 1) := by
    have h := Critical.tendsto_gridMass ha (probes y r i)
    rw [(probes_bump y r i).mass] at h
    exact h.congr' ((ha.eventually_le_const zero_lt_one).mono fun _ hk =>
      (Collision.integral_rounded _ hk).symm)
  have hm := tendsto_finsetProd Finset.univ fun i _ => ht i
  simp only [Finset.prod_const_one] at hm
  refine hm.congr fun k => ?_
  exact (integral_fintype_prod_eq_prod (μ := fun _ => volume)
    (fun i x => probes y r i (rounded (a k) x))).symm

def sample (S : LatticeFamily) (β : Length.Band) (a z : Spacing) (l : Fin n → Fin 2)
    (f : Fin n → RealTest) (W : SpinConfiguration 2 → ℝ) : ℝ :=
  ∫ σ, W σ * (∏ i, (z.val • S a σ) (componentTest (l i) (f i))) ∂(XY.freeState β).toMeasure

theorem error (hS : IsRawField S) (β : Length.Band) {a : Spacing} (ha : a.val ≤ 1)
    (z : Spacing) (l : Fin n → Fin 2) (y : Config 2 n) (r : ℕ)
    {W : SpinConfiguration 2 → ℝ} (hw : Continuous W) {δ ε : ℝ}
    (hr : Rotation.radius r < δ) (_hε : 0 < ε)
    (hb : ∀ w : Fin n → Site, dist (position a ∘ w) y < δ → |entry β z W l w - V| ≤ ε) :
    |sample S β a z l (probes y r) W - V * ∫ v, tests a (probes y r) v| ≤
      ε * ∫ v, tests a (probes y r) v := by
  obtain ⟨hi,he⟩ := quadrature_tensor hS β ha z hw l (probes y r)
  have hm : Integrable (tests a (probes y r)) :=
    Integrable.fintype_prod (f := fun i x => probes y r i (rounded a x))
      (μ := fun _ => volume) (fun i => Collision.integrable_rounded _ ha)
  rw [sample,he,← integral_const_mul,← integral_sub hi (hm.const_mul _),← Real.norm_eq_abs,
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hm.const_mul _) (.of_forall fun v => ?_)
  have hn : 0 ≤ tests a (probes y r) v :=
    Finset.prod_nonneg fun i _ => (probes_bump y r i).nonneg _
  rw [← sub_mul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hn]
  by_cases hz : tests a (probes y r) v = 0
  · rw [hz,mul_zero,mul_zero]
  refine mul_le_mul_of_nonneg_right (hb _ (lt_of_le_of_lt ?_ hr)) hn
  refine (dist_pi_le_iff (radius_pos r).le).mpr fun i => ?_
  exact Metric.mem_closedBall.mp ((probes_bump y r i).support (show probes y r i (rounded a (v i)) ≠ 0 from
    fun hzero => hz (Finset.prod_eq_zero (Finset.mem_univ i) hzero)))

theorem grid (hS : IsRawField S) (h : Reheat.Realization S b a z Q)
    (hu : Tendsto (fun k => position (a k) (u k)) atTop (𝓝 x))
    (hV : d.Level S Q 1 one_pos j l (relative y x) i t V)
    {F : ℕ → ℝ} (hf : ∀ r, Tendsto (fun k => sample S (b k) (a k) (z k) l (probes y r)
      (move (u k) (d.column (b k) (a k) j i t))) atTop (𝓝 (F r))) :
    Tendsto F atTop (𝓝 V) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hb⟩ := uniform h hu hV (half_pos hε)
  filter_upwards [radius_tendsto.eventually_lt_const hδ] with r hr
  have hm := mass h.fine y r
  have he := ((hf r).sub (hm.const_mul V)).abs
  have hl := hm.const_mul (ε/2)
  rw [Real.dist_eq]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [mul_one] at he hl
  refine le_of_tendsto_of_tendsto he hl ?_
  filter_upwards [hb,h.fine.eventually_le_const zero_lt_one] with k hk hk'
  exact error hS (b k) hk' (z k) l y r (continuous_move (d.column_continuous _ _ _ _ _) _)
    hr (half_pos hε) hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Smear
end
