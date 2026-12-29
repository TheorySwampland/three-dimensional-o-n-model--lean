module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Measure
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Axial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Flat.Round.Reading
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Flat.Round.Flat
import Mathlib.Tactic.Ring

/-! At a fixed cutoff, the source and observation both converge in the
field norm as curvature tends to zero. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe

open Critical Filter MeasureTheory Set Real
open scoped Topology InnerProductSpace

variable {μ : FieldLaw 2} {c Δ R : ℝ}
    (hu : Stress.UnitCovariance (μ.map fun x => c • x) Δ)

private theorem valued_sub_local (f g : RealTest) :
    valued hu (f-g) = valued hu f-valued hu g := by
  apply Lp.ext
  filter_upwards [valued_ae hu (f-g),valued_ae hu f,valued_ae hu g,
    Lp.coeFn_sub (valued hu f) (valued hu g)] with ω hfg hf hg hh
  rw [hfg,hh,Pi.sub_apply,hf,hg,componentTest,map_sub,map_sub]
  rfl

private theorem valued_smul_local (a : ℝ) (f : RealTest) :
    valued hu (a • f) = a • valued hu f := by
  apply Lp.ext
  filter_upwards [valued_ae hu (a • f),valued_ae hu f,Lp.coeFn_smul a (valued hu f)] with ω haf hf hh
  rw [haf,hh,Pi.smul_apply,hf,componentTest,map_smul,map_smul]
  rfl

private theorem valued_from_taylor {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0))
    (q : ℕ → RealTest) (f d : RealTest) {C : ℝ}
    (h : ∀ n, ‖valued hu (q n-f-s n • d)‖ ≤ C*(s n)^2) :
    Tendsto (fun n => valued hu (q n)) atTop (𝓝 (valued hu f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hv : Tendsto (fun n => ‖s n • valued hu d‖) atTop (𝓝 0) := by
    simpa only [zero_smul,norm_zero] using (hs.smul_const (valued hu d)).norm
  have hh := ((hs.pow 2).const_mul C).add hv
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    (by simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_add] using hh)
  have hb := h n
  rw [valued_sub_local hu,valued_sub_local hu,valued_smul_local hu] at hb
  have he := norm_add_le (valued hu (q n)-valued hu f-s n • valued hu d) (s n • valued hu d)
  rw [sub_add_cancel] at he
  exact he.trans (add_le_add hb le_rfl)

private theorem flatMass_tendsto {s : ℕ → ℝ} (hs : ∀ n, s n ∈ Icc (0:ℝ) 1)
    (ht : Tendsto s atTop (𝓝 0)) : Tendsto (fun n => flatMass (s n)) atTop (𝓝 (flatMass 0)) := by
  obtain ⟨C,hC,h⟩ := flatMass_taylor
  have hr : Tendsto (fun n => flatMass (s n)-flatMass 0-s n*flatMassSlope) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero,Real.norm_eq_abs]
    refine squeeze_zero (fun _ => abs_nonneg _) (fun n => h (s n) (hs n)) ?_
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using (ht.pow 2).const_mul C
  have hsum := ((hr.add (ht.mul_const flatMassSlope)).const_add (flatMass 0))
  simpa only [zero_mul,add_zero,sub_add_cancel,zero_add,add_sub_cancel] using hsum

include hu in
theorem measured_continuous_zero
    (hm : FirstZero.RegularLaw (μ.map fun x => c • x)) (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (hR : 0 < R) :
    ContinuousAt (fun s : Icc (0:ℝ) 1 => measured (μ.map fun x => c • x) Δ s.2 hR)
      ⟨0,⟨le_rfl,zero_le_one⟩⟩ := by
  refine tendsto_iff_seq_tendsto.mpr fun s hs => ?_
  have hs₀ : Tendsto (fun n => (s n:ℝ)) atTop (𝓝 0) := tendsto_subtype_rng.mp hs
  let q (n : ℕ) := roundTest Δ (s n).2.1 hR
  let f (n : ℕ) := flatTest Δ (s n).2
  let q₀ := roundTest Δ (s := 0) le_rfl hR
  let f₀ := flatTest Δ (s := 0) ⟨le_rfl,zero_le_one⟩
  have hq (n : ℕ) : Collision.Window (q n) := roundTest_window Δ (s n).2.1 hR
  have hq₀ : Collision.Window q₀ := roundTest_window Δ le_rfl hR
  obtain ⟨C,hC,hround⟩ := valued_round_taylor hu hΔ
  obtain ⟨D,hD,hflat⟩ := valued_flat_taylor hu hΔ
  have hsource : Tendsto (fun n => valued hu (q n)) atTop (𝓝 (valued hu q₀)) :=
    valued_from_taylor hu hs₀ q q₀ (roundSlopeTest Δ hR) (fun n => hround (s n).2 hR)
  have hsensor : Tendsto (fun n => valued hu (f n)) atTop (𝓝 (valued hu f₀)) :=
    valued_from_taylor hu hs₀ f f₀ (flatSlopeTest Δ) (fun n => hflat (s n).2)
  have he (t : ℝ) : Integrable (fun ω => exp (t*((c • ω) (componentTest 0 q₀)))) μ.toMeasure :=
    (scale_law μ c).integrable_comp_of_integrable
      (field_gaussian hm hq₀ (le_max_left 0 _) (le_max_right 0 _) t).1
  have hpartition := window_limit hu hm hq hsource (valued_ae hu q₀) he (memLp_const (1:ℝ))
  simp only [one_mul,← partition_map] at hpartition
  have hzero := Probe.partition_pos hm hq₀
  have hn := (hsource.norm.pow 2).const_mul 2
  obtain ⟨B,hB⟩ := hn.isCompact_insert_range.bddAbove
  have hb (n) : 2*‖valued hu (q n)‖^2 ≤ B :=
    hB (mem_insert_of_mem _ (mem_range_self n))
  choose E hE hbound using fun n => window_exponential hu hm (hq n) (hb n) 1
  have hread (n : ℕ) (v : RealTest) :
      ⟪valued hu v,E n⟫_ℝ =
        ∫ ω, (c • ω) (componentTest 0 v)*exp ((c • ω) (componentTest 0 (q n))) ∂μ.toMeasure := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [valued_ae hu v,hE n,valued_ae hu (q n)] with ω hv he hq
    rw [Real.inner_apply,hv,he,one_mul,hq]
  have hfixed := window_limit hu hm hq hsource (valued_ae hu q₀) he (valued_mem hu f₀)
  have hfix := hfixed.congr (fun n => (hread n f₀).symm)
  have hdiff : Tendsto (fun n => ⟪valued hu (f n)-valued hu f₀,E n⟫_ℝ) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    have hd := ((tendsto_iff_norm_sub_tendsto_zero.mp hsensor).mul_const
      (sqrt (max 2 B * exp ((1:ℝ)^2/Stress.Fixed.Construction.Signal.rate B))))
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (by simpa only [zero_mul] using hd)
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hbound n) (norm_nonneg _))
  have hnum := (hfix.add hdiff).congr (fun n => by rw [inner_sub_left,add_sub_cancel, hread])
  rw [add_zero] at hnum
  have hmass := flatMass_tendsto (fun n => (s n).2) hs₀
  have hmass₀ := flatMass_pos (s := 0) ⟨le_rfl,zero_le_one⟩
  change Tendsto (fun n => measured (μ.map fun x => c • x) Δ (s n).2 hR) atTop
    (𝓝 (measured (μ.map fun x => c • x) Δ (s := 0) ⟨le_rfl,zero_le_one⟩ hR))
  simp_rw [measured,mean_map]
  exact (hnum.div hpartition hzero.ne').div hmass hmass₀.ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe
