module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Preparation

/-! Analyticity in the position of the distant point for variable
central readings. Reflection at the two fixed margins gives a
uniform disk, independent of the point width. -/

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
open Detection.Positive (Window)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open Stress.Fixed (prediction_smul)
open Stress.Fixed.Construction (prediction_wall)
open Stress.Fixed.Gap.Compact (productControl)
open NonGaussian.Threshold (free_at_chi)
variable {a : κ → ℝ} {Y : κ → ι → Wall.Observable}
  {X : ι → Observable} {y : ℝ}

private theorem position_add (q : Fin 3) (N : ι → ℕ) (ε : κ) (i : ι) (y t : ℝ) :
    offset y t (N i) • (Normal.axis q).v + position q N y ε i = position q N t ε i := by
  funext u
  by_cases hu : u = q
  · subst u
    simp [offset,position,zsmul_eq_mul]
  · simp [position,hu]

private theorem high (hs : 0 < s) (hy : 32 * s < y) (q : Fin 3) (N : ι → ℕ) (ε : κ)
    (j : ι) : 32 * (⌊s * N j⌋₊ : ℤ) ≤ position q N y ε j q := by
  rw [position,Pi.single_eq_same]
  suffices h : 32 * ⌊s * N j⌋₊ ≤ ⌊y * N j⌋₊ by exact_mod_cast h
  apply Nat.le_floor
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hy.le (Nat.cast_nonneg (α := ℝ) (N j)),
    Nat.floor_le (show 0 ≤ s * N j by positivity)]

private theorem positive {F : Observable} (hf : IsBoundedObservable F) (r : ℕ) :
    0 ≤ prediction F r := by
  rw [prediction_wall hf.1]
  exact integral_nonneg fun _ => abs_nonneg _

theorem window_chart (q : Fin 3) (ht : Current.BoundedTwist) (hd : 0 ≤ d) (hc : 0 < C)
    (hn : Tendsto N l atTop) (ha : Tendsto a m (𝓝 0))
    (hw : ∀ᶠ ε in m, 0 < a ε ∧ Window l N (Y ε) (a ε) d C)
    (hs : 0 < s) (hx : Probe l N s X) (hy : 32 * s < y) :
    ∃ M ≥ (0 : ℝ), Chart (m.curry l) (fun z => N z.2)
      (pairing X (translated q N a d Y)) y (s / 2) M := by
  obtain ⟨D,hD,hfull⟩ := Detection.Positive.full (N := N) (l := l) ht hd hc
  obtain ⟨B,_,hb⟩ := productControl free_at_chi ht
  let A := D * s ^ (-d)
  have hl : Tendsto (fun i => (⌊s * N i⌋₊ : ℝ) / (N i)) l (𝓝 s) :=
    (tendsto_nat_floor_mul_div_atTop hs.le).comp (tendsto_natCast_atTop_atTop.comp hn)
  refine ⟨(B ^ 2 * A ^ 2 + B ^ 2 * 1 ^ 2) / 2,by positivity,eventually_curry_iff.mpr ?_⟩
  filter_upwards [hw,ha.eventually_le_const (by positivity : 0 < s/16)] with ε hε hu
  have hp := hε.1
  have hv := hfull hp (show 16 * a ε ≤ s by linarith only [hu]) hn hε.2
  filter_upwards [hx,hv,hn.eventually (eventually_gt_atTop 0),
    ((tendsto_nat_floor_mul_atTop _ hs).comp hn).eventually (eventually_ge_atTop 2),
    hl.eventually_const_le (half_lt_self hs)] with j hj he hn' hk hh
  let Z : Observable := (a ε) ^ (-d) • ⇑(Y ε j)
  have hz : IsBoundedObservable Z :=
    (IsBoundedObservable.of_continuous (Y ε j).continuous).smul _
  have hz' : DependsOn Z (box ⌊s * N j⌋₊ : Set Site) :=
    fun _ _ h => congrArg ((a ε) ^ (-d) * ·) (he.1 h)
  have hz'' : prediction Z ⌊s * N j⌋₊ ≤ A := by
    unfold Z A
    rw [prediction_smul,abs_of_pos (Real.rpow_pos_of_pos hp _)]
    refine (mul_le_mul_of_nonneg_left he.2 (by positivity)).trans_eq ?_
    rw [Real.div_rpow hp.le hs.le,Real.rpow_neg hp.le,Real.rpow_neg hs.le]
    field_simp
  rw [div_eq_mul_inv _ (N j : ℝ)] at hh
  obtain ⟨H,hH,hB,hI⟩ := disk hb q hk (high hs hy q N ε j) hj.1 hj.2.1 hz hz'
    (by positivity : 0 < (N j : ℝ)⁻¹) hh
  refine ⟨H,hH,fun z h => (hB z h).trans ?_,fun t h => ?_⟩
  · refine div_le_div_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (positive hz _) hz'' _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (positive hj.1 _) hj.2.2 _)
        (sq_nonneg _))) (by norm_num)
  · have hi := hI (offset y t (N j)) h
    rw [position_add] at hi
    exact hi

private theorem nebot [l.NeBot] [m.NeBot] : (m.curry l).NeBot := by
  constructor
  intro he
  have hu : ∀ᶠ _ in m.curry l, False := by simp [he]
  obtain ⟨_,h⟩ := (eventually_curry_iff.mp hu).exists
  exact h.exists.choose_spec

theorem mixed_analytic [l.NeBot] [m.NeBot] (q : Fin 3) (ht : Current.BoundedTwist)
    (hd : 0 ≤ d) (hc : 0 < C) (hn : Tendsto N l atTop) (ha : Tendsto a m (𝓝 0))
    (hw : ∀ᶠ ε in m, 0 < a ε ∧ Window l N (Y ε) (a ε) d C)
    (hs : 0 < s) (hx : Probe l N s X) (hy : 32 * s < y)
    (h : ∀ t : ℝ, 32 * s < t →
      Tendsto (pairing X (translated q N a d Y) t) (m.curry l)
        (𝓝 (mixed l m X (translated q N a d Y) t))) :
    AnalyticAt ℝ (mixed l m X (translated q N a d Y)) y := by
  let := nebot (l := l) (m := m)
  obtain ⟨M,hM,hc'⟩ := window_chart q ht hd hc hn ha hw hs hx hy
  exact hc'.analytic (hn.comp (tendsto_snd.mono_left curry_le_prod))
    (by linarith) (half_pos hs) hM ((eventually_gt_nhds hy).mono h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
end
