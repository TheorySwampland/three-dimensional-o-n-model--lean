module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Rough.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Window

/-! Along real logarithmic time the rate of the normalizing probe
and its derivative are bounded by compactness of the joint moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Rough

open Critical NonGaussian Filter MeasureTheory
open Speed (spacing)
open Observation (generator)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest}
    {d : Spacing} {x : ℝ}
open Observation (variation rate)

def rateSlope (μ : FieldLaw 2) (p : RealTest) :=
  variation μ (fun _ => 0) ![p,generator p] - 2 * rate μ p * rate μ p

def field (ν : ProbabilityMeasure Ω) (S : LatticeFamily) (p : RealTest) (x : ℝ) :=
  law ν S (probeUnit ν S p) (spacing x)

theorem rate_deriv (hS : IsRawField S) (hx : 0 < probeNorm ν S p (spacing x)) :
    HasDerivAt (fun s => rate (field ν S p s) p) (rateSlope (field ν S p x) p) x := by
  simpa only [rateSlope,field,rate,Nat.cast_ofNat] using
    Observation.hasDerivAt_word hS hx (fun _ : Fin 2 => 0) ![p,generator p]

theorem slope_continuous (hS : IsRawField S) (hx : 0 < probeNorm ν S p (spacing x)) :
    ContinuousAt (fun s => rateSlope (field ν S p s) p) x := by
  have hr := (rate_deriv hS hx).continuousAt
  have hv : ContinuousAt
      (fun s => variation (field ν S p s) (fun _ => 0) ![p,generator p]) x := by
    unfold ContinuousAt variation
    exact tendsto_finsetSum _ fun j _ =>
      (Observation.hasDerivAt_word hS hx (fun _ => 0)
        (Function.update ![p,generator p] j (generator (![p,generator p] j)))).continuousAt
  exact hv.sub ((continuousAt_const.mul hr).mul hr)

theorem rate_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    ∃ C ≥ (0:ℝ), ∀ᶠ x in atTop,
      |rate (field ν S p x) p| ≤ C ∧ |rateSlope (field ν S p x) p| ≤ C := by
  let f (μ : FieldLaw 2) := |rate μ p| + |rateSlope μ p|
  suffices ∃ C ≥ (0:ℝ), ∀ᶠ x in atTop, f (field ν S p x) ≤ C by
    obtain ⟨C,hC,h⟩ := this
    exact ⟨C,hC,h.mono fun _ hx => ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans hx,
      (le_add_of_nonneg_left (abs_nonneg _)).trans hx⟩⟩
  by_contra h
  have hb (n : ℕ) : ∃ s : ℝ, n ≤ s ∧ n < f (field ν S p s) := by
    by_contra! hn
    exact h ⟨n,Nat.cast_nonneg _,eventually_atTop.mpr ⟨n,hn⟩⟩
  choose s hs he using hb
  have ht : Tendsto s atTop atTop := tendsto_atTop_mono hs tendsto_natCast_atTop_atTop
  have hv : Vanishing (spacing ∘ s) := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
  obtain ⟨k, μ, hk, hl, _⟩ := probe_extract hν hS hp hv
  have hr := Observation.sync_rate hl p
  have hG := Observation.sync_variation hl (fun _ => 0) ![p,generator p]
  have hf : Tendsto (fun j => f (field ν S p (s (k j)))) atTop (𝓝 (f μ)) :=
    hr.abs.add (hG.sub ((hr.const_mul 2).mul hr)).abs
  have hu : Tendsto (fun j => (k j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk.tendsto_atTop
  obtain ⟨j,hj,hj'⟩ := ((hf.eventually_lt_const (lt_add_one _)).and
    (hu.eventually_ge_atTop (f μ + 1))).exists
  exact (he (k j)).not_ge (hj.le.trans hj')

def acceleration (ν : ProbabilityMeasure Ω) (S : LatticeFamily) (p : RealTest)
    (d : Spacing) (j : Fin 2) (f : RealTest) (x : ℝ) (σ : Ω) :=
  Seed.velocity ν S p d j (generator f) x σ -
    (rateSlope (field ν S p x) p * Seed.input ν S p d j f x σ +
      rate (field ν S p x) p * Seed.velocity ν S p d j f x σ)

theorem velocity_deriv (hS : IsRawField S) (hx : 0 < probeNorm ν S p (spacing x))
    (d : Spacing) (j : Fin 2) (f : RealTest) (σ : Ω) :
    HasDerivAt (fun s => Seed.velocity ν S p d j f s σ)
      (acceleration ν S p d j f x σ) x :=
  (Seed.input_derivative hS d j (generator f) hx σ).fun_sub
    ((rate_deriv hS hx).fun_mul (Seed.input_derivative hS d j f hx σ))

theorem acceleration_continuous (hS : IsRawField S) (hx : 0 < probeNorm ν S p (spacing x))
    (d : Spacing) (j : Fin 2) (f : RealTest) (σ : Ω) :
    ContinuousAt (Function.uncurry (acceleration ν S p d j f)) (x,σ) := by
  have hfst : ContinuousAt Prod.fst (x,σ) := continuous_fst.continuousAt
  have hs := (slope_continuous hS hx).comp hfst
  have hr := (rate_deriv hS hx).continuousAt.comp hfst
  have hu := hs.mul (Seed.continuousAt_input hS d j f hx σ)
  have hv := hr.mul (Seed.continuousAt_velocity hS d j f hx σ)
  exact (Seed.continuousAt_velocity hS d j (generator f) hx σ).sub (hu.add hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Rough
end
