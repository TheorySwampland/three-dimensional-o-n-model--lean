module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Clamp
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Source.Prediction

/-! Short mirrors require no information about the radial expansion.
The absolute value of the clipped residual is bounded by the original
positive preparation, whose own mirror is controlled from a smaller
free prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Shell (mirror flip_bounded mirror_le_prediction_bounded)
open Stress.Fixed.Construction.WallGate (cost_inner)
open Wall (Observable Pair)
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open scoped Topology

variable {X W : Observable} {r : ℕ} {c : ℝ}

theorem Portion.mirror_le (hw : Portion X r W) (hc : c ∈ Set.Icc (0:ℝ) 1) (k : ℕ) :
    valueAt X W c r k ≤ mirror (XY.freeState betaChi) X (distance r k) := by
  let ν := XY.freeState betaChi
  let h : ℤ := 2 * (distance r k : ℤ)
  have hi (G : Observable) : Integrable
      (fun σ => G σ * G (σ ∘ axisReflection 2 h)) ν.toMeasure := by
    have hb : IsBoundedObservable G := .of_continuous G.continuous
    exact (hb.mul (flip_bounded hb 2 h)).integrable ν
  refine Real.sqrt_le_sqrt (integral_mono (hi (W - c • X)) (hi X) fun σ => ?_)
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul (hw.abs_le hc σ) (hw.abs_le hc _) (abs_nonneg _)
    ((hw.nonneg σ).trans (hw.le σ))

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {P : ι → Pair} {A d : ℝ}

theorem short (ht : Current.BoundedTwist) (ha : SourceBounds l N P d A)
    (hn : Tendsto N l atTop) :
    ∃ C > (0:ℝ), ∀ (q : ℕ → ℕ) (s : ℝ), 0 < s →
      Tendsto (fun n => (q n : ℝ) / n) atTop (𝓝 s) →
      ∀ᶠ i in l, ∀ W, Portion (P i).X (2 * q (N i)) W →
        ∀ c ∈ Set.Icc (0:ℝ) 1, ∀ k, valueAt (P i).X W c (2 * q (N i)) k ≤ C / s^d := by
  obtain ⟨C,hC,h⟩ := cost_inner ht
  refine ⟨C * A,mul_pos hC ha.positive,?_⟩
  intro q s hs hq
  let t (n : ℕ) := ⌊(s/4)*n⌋₊
  have h₁ : Tendsto (fun n => (t n : ℝ)/n) atTop (𝓝 (s/4)) :=
    (tendsto_nat_floor_mul_div_atTop (by positivity : 0 ≤ s/4)).comp tendsto_natCast_atTop_atTop
  have h₂ : Tendsto (fun n => (↑(4*t n : ℕ) : ℝ)/n) atTop (𝓝 s) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc,
      show 4 * (s/4) = s by ring] using h₁.const_mul (4:ℝ)
  have h₃ : ∀ᶠ n : ℕ in atTop, 8*t n < 4*q n := by
    filter_upwards [((h₁.const_mul 8).eventually_lt (hq.const_mul 4)
      (by linarith only [hs])),eventually_gt_atTop 0] with n hlt hpos
    rw [← mul_div_assoc,← mul_div_assoc,div_lt_div_iff_of_pos_right (by positivity)] at hlt
    exact_mod_cast hlt
  have h₄ : Tendsto t atTop atTop :=
    tendsto_nat_floor_mul_atTop _ (by positivity : 0 < s/4)
  filter_upwards [ha.test t (s/4) (by positivity) h₁,ha.test (fun n => 4*t n) s hs h₂,
    hn.eventually h₃,(h₄.comp hn).eventually (eventually_ge_atTop 2)]
    with i hi hj hu hr W hw c hc k
  change 2 ≤ t (N i) at hr
  have he : 8*t (N i) < distance (2*q (N i)) k :=
    lt_of_lt_of_le (by omega : 8*t (N i) < 2*(2*q (N i))) (distance_le _ _)
  have hd := hi.1.mono (Finset.coe_subset.mpr
    (Critical.Cut.box_subset (by omega : t (N i)/2 ≤ t (N i))))
  have hb := mirror_le_prediction_bounded free_at_chi (by omega) hC
    (h _ hr) (.of_continuous (P i).X.continuous) hd he
  refine (hw.mirror_le hc k).trans (hb.trans ?_)
  rw [Delete.Source.prediction_eq (by omega) (P i).near_nonneg,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hj.2.2.1 hC.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing
