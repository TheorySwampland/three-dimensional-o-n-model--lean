module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Preparation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Inner

/-! Each fixed positive-width preparation has zero vacuum mean in
the lattice limit. This already follows from the mirror estimates
at arbitrarily large fixed doubling distances. No infinite exterior
point, matching denominator or uniform bound in the width is used. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.SourceMean

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed.Shell (mirror mirror_pair_le)
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open Exclusion.Detection.Mixing (factor factor_pos distance distance_le)
open Delete.Exterior (limits translated position)
open scoped Topology

variable {r s : ℕ} {ι κ : Type*} {l : Filter ι} {m : Filter κ}
  {N : ι → ℕ} {C d b : ℝ} {Z : ι → Wall.Observable}

private theorem one (X : Wall.Observable) (hx : DependsOn X (box r : Set Site)) (hr : r ≤ s) :
    (∫ σ, X σ ∂vacuum) ≤ mirror (XY.freeState betaChi) X s := by
  have hX := Exclusion.Detection.Mixing.inside X hx
  have hu := mirror_pair_le free_at_chi hX.measurable hX.memLp hx
    (Y := fun _ => 1) measurable_const (memLp_const _) (fun _ _ _ => rfl) hr
  simpa [mirror] using hu

theorem abs_mean (X : Wall.Observable) (hx : DependsOn X (box r : Set Site)) (hr : r ≤ s) :
    |∫ σ, X σ ∂vacuum| ≤ mirror (XY.freeState betaChi) X s := by
  have hh : DependsOn (⇑(-X)) (box r : Set Site) :=
    fun _ _ h => congrArg Neg.neg (hx h)
  have hm := one (-X) hh hr
  simp only [mirror,ContinuousMap.neg_apply,neg_mul_neg,integral_neg] at hm
  exact abs_le.mpr ⟨neg_le.mp hm,one X hx hr⟩

theorem window (hd : 0 < d) (h : Exclusion.Detection.Positive.Window l N Z b d C) :
    Tendsto (fun i => ∫ σ, Z i σ ∂vacuum) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht : Tendsto factor atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const
      (by norm_num : (0:ℝ) < 2)
  obtain ⟨k,hk⟩ := (((tendsto_rpow_atTop hd).comp ht).atTop_mul_const hε).eventually
    (eventually_gt_atTop C) |>.exists
  filter_upwards [h.localize,h.decay k] with i hi hi'
  rw [Real.dist_eq,sub_zero]
  have hr : Exclusion.Detection.Positive.radius b (N i) ≤ distance (Exclusion.Detection.Positive.radius b (N i)) k :=
    (show Exclusion.Detection.Positive.radius b (N i) ≤ 2 * Exclusion.Detection.Positive.radius b (N i) by omega).trans (distance_le _ _)
  have hf := Real.rpow_pos_of_pos (factor_pos k) d
  exact (mul_lt_mul_iff_right₀ hf).mp
    (((mul_le_mul_of_nonneg_left (abs_mean _ hi.1 hr) hf.le).trans hi').trans_lt hk)

private theorem flatten {f : κ × ι → ℝ}
    (h : ∀ᶠ e in m, Tendsto (fun i => f (e,i)) l (𝓝 0)) :
    Tendsto f (m.curry l) (𝓝 0) := by
  intro S hs
  exact eventually_curry_iff.mpr (h.mono fun _ he => he hs)

variable {a : κ → ℝ} {X Y : κ → ι → Wall.Observable}
  {P : ℝ × κ × ι → Pair} {q : Fin 3} {B : ℝ}

theorem pair (hd : 0 < d)
    (hX : ∀ᶠ e in m, Exclusion.Detection.Positive.Window l N (X e) (a e) d C)
    (hY : ∀ᶠ e in m, Exclusion.Detection.Positive.Window l N (Y e) (a e) d B)
    (hx : Exclusion.Detection.Positive.Represents l m a d X P)
    (hy : Delete.Exterior.Represents l m (translated q N a d Y) d P) :
    ∀ᶠ y : ℝ in atTop,
      Tendsto (fun z => ∫ σ, (P (y,z)).X σ ∂vacuum) (m.curry l) (𝓝 0) ∧
      Tendsto (fun z => ∫ σ, (P (y,z)).Y σ ∂vacuum) (m.curry l) (𝓝 0) := by
  filter_upwards [eventually_curry_iff.mp hx,eventually_curry_iff.mp hy] with y he he'
  constructor
  · apply flatten
    filter_upwards [hX,eventually_curry_iff.mp he] with e h₁ h₂
    have ht := (window hd h₁).const_mul (a e ^ (-d))
    rw [mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [h₂] with i hi
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun σ => (hi σ).symm)
  · apply flatten
    filter_upwards [hY,eventually_curry_iff.mp he'] with e h₁ h₂
    have ht := ((window hd h₁).const_mul (a e ^ (-d))).const_mul (y^(2*d))
    rw [mul_zero,mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [h₂] with i hi
    rw [← Stress.Fixed.integral_translate free_at_chi (position q N y e i)
      (Y e i).continuous.measurable,← integral_const_mul,← integral_const_mul]
    exact integral_congr_ae (.of_forall fun σ => (hi σ).symm)

theorem prepared {F : Selection.Threshold.Fiber} {χ ψ : F.Charge}
    {K J : Exclusion.Detection.Positive.Family N a} (hd : 0 < F.bottom χ)
    (hn : Tendsto N l atTop) (ha : ∀ᶠ e in m, 0 < a e)
    (hK : Exclusion.Detection.Positive.Preparation F χ l m N a K C)
    (hJ : Exclusion.Detection.Positive.Preparation F ψ l m N a J B) (he : F.bottom ψ = F.bottom χ)
    (hx : Exclusion.Detection.Positive.Represents l m a (F.bottom χ) (Exclusion.Detection.Positive.sample K) P)
    (hy : Delete.Exterior.Represents l m
      (translated q N a (F.bottom χ) (Exclusion.Detection.Positive.sample J)) (F.bottom χ) P) :
    ∀ᶠ y : ℝ in atTop,
      Tendsto (fun z => ∫ σ, (P (y,z)).X σ ∂vacuum) (m.curry l) (𝓝 0) ∧
      Tendsto (fun z => ∫ σ, (P (y,z)).Y σ ∂vacuum) (m.curry l) (𝓝 0) := by
  have hv := hJ.window hn ha
  rw [he] at hv
  exact pair hd (hK.window hn ha) hv hx hy


/-- The original single-wall gate works for each sufficiently distant
finite point separately. In particular the two infinite-distance
limits need not be interchanged. -/
theorem gate_at {t A : ℝ} (ht : 0 < t) (hn : Tendsto N l atTop)
    (hb : SourceBounds (limits l m) (fun z => N z.2.2) P d A)
    (hm : ∀ᶠ y : ℝ in atTop,
      Tendsto (fun z => ∫ σ, (P (y,z)).X σ ∂vacuum) (m.curry l) (𝓝 0) ∧
      Tendsto (fun z => ∫ σ, (P (y,z)).Y σ ∂vacuum) (m.curry l) (𝓝 0)) :
    ∀ᶠ y : ℝ in atTop, Tendsto (fun z =>
      (∫ σ, gate ⌊t * N z.2⌋₊ (P (y,z)) σ ∂vacuum) +
        ∫ σ, 1 - gate ⌊t * N z.2⌋₊ (P (y,z)) σ ∂(fieldMeasure (P (y,z))).toMeasure)
          (m.curry l) (𝓝 0) := by
  let r : ℕ → ℕ := fun n => ⌊t * (n:ℝ)⌋₊
  have hr : Tendsto (fun n => (r n : ℝ) / n) atTop (𝓝 t) :=
    (tendsto_nat_floor_mul_div_atTop ht.le).comp tendsto_natCast_atTop_atTop
  have hk : ∀ᶠ z in m.curry l, 4 ≤ r (N z.2) :=
    eventually_curry_iff.mpr (.of_forall fun _ =>
      ((tendsto_nat_floor_mul_atTop _ ht).comp hn).eventually (eventually_ge_atTop 4))
  filter_upwards [hm,eventually_curry_iff.mp (hb.test r t ht hr)] with y hy hs
  have h := hy.1.add hy.2
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun i => ?_) ?_
  · exact add_nonneg (integral_nonneg (gate_pos _ _))
      (integral_nonneg fun σ => sub_nonneg.mpr (gate_le ..))
  filter_upwards [hs,hk] with z hz hz'
  exact add_le_add (gate_vacuum ..) (gate_source hz' hz.1 hz.2.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.SourceMean
