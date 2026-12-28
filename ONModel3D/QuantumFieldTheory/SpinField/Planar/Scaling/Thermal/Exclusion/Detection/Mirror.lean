module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Corridor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Detector.Inspection
import Mathlib.Tactic.FieldSimp

/-! Cancel the two preparation costs at the intermediate inspection
radii. Only decay of the centred one-mirror remainder is required,
at fixed physical radii and fixed ratios of radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Delete.Bond (Sample labels edge label_eq connected_mono signed record)
open Colour (Leg)
open Wall (Geometry active scale)
open XY.Current (internalBonds mem_internal)
open NonGaussian.Charge.Tail (radius)
open NonGaussian.NearLeg (cast_radius)

open Stress.Fixed.Shell (mirror)
open NonGaussian (betaChi)
open Mixing (Between)
open scoped Topology

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {P : ι → Wall.Pair}
  {q : ℕ → ℕ} {s A C d α : ℝ} {S : ℕ}

/-- The subtraction coefficient is chosen once for all intervening
radii. Both tests and coefficients may vary with the lattice. -/
def Decay (l : Filter ι) (N : ι → ℕ) (P : ι → Wall.Pair) (α d C : ℝ) : Prop :=
  ∀ (q : ℕ → ℕ) (s : ℝ), 0 < s →
    Tendsto (fun n => (q n : ℝ) / n) atTop (𝓝 s) →
    ∀ S : ℕ, 4 ≤ S → ∀ᶠ i in l,
      let u := q (N i)
      ∀ f : Wall.Observable, Mixing.Test (Wall.rim (box u) : Set Site) f →
        ∃ c ∈ Set.Icc (0 : ℝ) 1, ∀ h : ℕ, 2*(2*u) ≤ h → h ≤ S*(2*u) →
          (h : ℝ)^α * mirror (XY.freeState betaChi)
            (Wall.predict (box u) (P i).X * f - c • (P i).X) h ≤
          (↑(2*u : ℕ) : ℝ)^α * (C / (8*s)^d)

theorem Decay.mirror (h : Decay l N P α d C) (ha : SourceBounds l N P d A)
    (hn : Tendsto N l atTop) (hs : 0 < s)
    (hq : Tendsto (fun n => (q n : ℝ) / n) atTop (𝓝 s)) (hS : 4 ≤ S) :
    ∀ᶠ i in l, ∀ {D : Finset Site} (hp : Between (P i) (box (q (N i))) D),
      Mixing.Mirror hp.pair (2 * q (N i)) (S * (2 * q (N i))) α d (max A C * A) := by
  have ht : Tendsto q atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    refine (hq.pos_mul_atTop hs tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn'
    exact div_mul_cancel₀ _ (by positivity)
  have h₁ : Tendsto (fun n => (↑(4*(2*q n) : ℕ) : ℝ) / n) atTop (𝓝 (8*s)) := by
    convert (hq.const_mul 8) using 1
    funext n
    push_cast
    ring
  have h₂ : Tendsto (fun n => (↑(4*(S*(2*q n)) : ℕ) : ℝ) / n)
      atTop (𝓝 (S*(8*s))) := by
    convert (h₁.const_mul (S : ℝ)) using 1
    funext n
    push_cast
    ring
  have hX := ha.test (fun n => 4*(2*q n)) (8*s) (by positivity) h₁
  have hY := ha.test (fun n => 4*(S*(2*q n))) (S*(8*s)) (by positivity) h₂
  have hA := ha.positive
  have hM : 0 < max A C := hA.trans_le (le_max_left ..)
  filter_upwards [h q s hs hq S hS, hX, hY, (ht.comp hn).eventually (eventually_ge_atTop 1)]
    with i hm hx hy hpos
  intro D hp
  have hu : 0 < (↑(2*q (N i) : ℕ) : ℝ) := by
    change 1 ≤ q (N i) at hpos
    positivity
  refine ⟨max A C / (8*s)^d, by positivity,
    hx.2.2.1.trans (div_le_div_of_nonneg_right (le_max_left ..) (by positivity)), ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_left hy.2.2.2
      (by positivity : 0 ≤ max A C / (8*s)^d)).trans_eq ?_
    rw [Nat.cast_mul S, mul_div_cancel_right₀ _ hu.ne',
      Real.mul_rpow (Nat.cast_nonneg S) (by positivity)]
    field_simp
  · intro f hf
    obtain ⟨c,hc,hg⟩ := hm f hf
    refine ⟨c,hc,fun r hr hr' => (hg r hr hr').trans ?_⟩
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (le_max_right ..)
      (by positivity)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection
end
