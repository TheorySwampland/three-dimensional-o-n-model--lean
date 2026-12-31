module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Block.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Reading.Realize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Merge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Construct the translated angular field from the actual weighted
private experiment, including the exact exterior density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Extract

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (combine group grouped grouped_mass child)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed (IsBoundedObservable)
open Joining.Experiment (Layout Rows Prices)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] {m L R : ℕ} {v : Site} {D : Layout m}
    {P : Sensor A 0 L}
variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {U : Type} [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route A (Word A m)} {J : Word A m → Law U} {b : U → A}
    {G : Balance.Book (Word A m) U}
    {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν)
    (r : Rows D A) (t : Balance.Track A ρ J b G) (p : Prices D A)

local notation "a₀" => Joining.Experiment.Rows.volume r t p hν
local notation "c₀" => normalizer hν r t p

set_option maxHeartbeats 600000 in
theorem sample (h : Plane r P v R) (g : (a₀).Readings) (x : Word (Word A m) R)
    (F : Ω → ℝ) (hf : IsBoundedObservable F) :
    (∫ ω in Tilt.event ((a₀).seed g) v x, F (Reading.shift m L v ω.1) ∂(a₀).paid) =
      ∫ σ, exterior hν r t p h σ * Real.exp (Angle.tilt (fun z => logWeight p (v+z)) R x) *
        P.weight (Angle.flat x) σ * F σ ∂ν.toMeasure := by
  obtain ⟨B,hB⟩ := hf.2
  have hs : MeasurePreserving (Reading.shift m L v) ν.toMeasure ν.toMeasure :=
    shift_preserving hν _
  have ht : Stress.Fixed.Gap.Report.Test (fun q : Ω × (a₀).State => F (Reading.shift m L v q.1)) B :=
    ⟨hf.1.comp (hs.measurable.comp measurable_fst),fun q => hB _⟩
  let G (σ : Ω) := exterior hν r t p h σ * Real.exp (Angle.tilt (fun z => logWeight p (v+z)) R x) *
    P.weight (Angle.flat x) σ * F σ
  have hm : Measurable G := (((exterior_bounded hν r t p h).1.mul_const _).mul
    (P.weight_test _).1).mul hf.1
  have hu := integral_map (μ := ν.toMeasure) hs.measurable.aemeasurable hm.aestronglyMeasurable
  rw [hs.map_eq] at hu
  refine ((a₀).event_mean g v x ht).trans (Eq.trans ?_ hu.symm)
  refine integral_congr_ae (.of_forall fun σ => ?_)
  unfold G exterior
  simp only [reverse_shift]
  exact conditional hν r t p h σ x _

set_option maxHeartbeats 600000 in
theorem positive (h : Plane r P v R) (g : (a₀).Readings) (x : Word (Word A m) R) :
    0 < ((a₀).seed g).law v R x := by
  let d := Real.exp (Angle.tilt (fun z => logWeight p (v+z)) R x)
  let f (σ : Ω) := exterior hν r t p h σ * d * P.weight (Angle.flat x) σ
  have ht := sample hν r t p h g x (fun _ => 1) ⟨measurable_const,1,fun _ => abs_one.le⟩
  have he : ((a₀).seed g).law v R x = ∫ σ, f σ ∂ν.toMeasure := by
    rw [← Tilt.event_mass]
    simpa only [setIntegral_const,smul_eq_mul,mul_one] using! ht
  have hp (σ : Ω) : 0 < f σ :=
    mul_pos (mul_pos (exterior_pos hν r t p h _) (Real.exp_pos _)) (P.weight_pos _ _)
  have hm : IsBoundedObservable f := by
    have hw := P.weight_test (Angle.flat x)
    exact ((exterior_bounded hν r t p h).mul
      (show IsBoundedObservable (fun _ : Ω => d) from ⟨measurable_const,_,fun _ => le_rfl⟩)).mul
        ⟨hw.1,1,hw.2⟩
  rw [he,integral_pos_iff_support_of_nonneg (fun x => (hp x).le) (hm.integrable ν),
    show Function.support f = Set.univ from Set.eq_univ_of_forall (fun x => (hp x).ne'),measure_univ]
  exact zero_lt_one

variable {κ δ : ℝ} {q : Reference.Letters A} (hp : Reported ν q P κ δ)
    (h : Plane r P v R)

def field (g : (a₀).Readings) : Tilt.Field ((a₀).seed g) v R R L where
  ν := ν
  p := q
  P := P
  κ := κ
  δ := δ
  free := hν
  reported := hp
  W z := logWeight p (v+z)
  G := exterior hν r t p h
  nonneg σ := (exterior_pos hν r t p h σ).le
  bounded := exterior_bounded hν r t p h
  outer := h.remote_eq p c₀
  spin ω := Reading.shift m L v ω.1
  measurable := (StatisticalMechanics.continuous_shift _).measurable.comp measurable_fst
  positive := positive hν r t p h g
  sample := sample hν r t p h g

theorem realizes {n ℓ : ℕ} (hl : 3 ≤ ℓ) (hn : n ≤ R)
    (hr : combine n m + (ℓ+1+7) ≤ combine R m) :
    (field hν r t p hp h (Reading.readings a₀ hp (logWeight p))).Realizes n ℓ :=
  Reading.realize _ rfl rfl (fun _ => rfl) (fun _ => rfl) hl hn hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Extract
end
