module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Second
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse.Moment
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Four.Free
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Boundary
import ONModel3D.QuantumFieldTheory.SpinField.Critical.AxisWick
import Mathlib.Tactic.Positivity

/-! Fixed even moments of the original linear window throughout the
thermal band, in the magnetic unit of its own row. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot

open MeasureTheory StatisticalMechanics PhaseDiagram Critical NonGaussian
open Equator.Window.Ramp.Budget
open Equator.Window.Ramp.Budget.Trial.Relay (reading offset reading_apply continuous_reading)
open Plan.Scale (leg)

private theorem coordinate_moment (b : Length.Band) (F : Finset Site) {a C : ℝ} (ha : 0 ≤ a)
    (hC : (∫ σ, ‖reading F a σ‖ ^ 2 ∂(XY.freeState b).toMeasure) ≤ C)
    (i : Fin (2 : ℕ+)) (k : ℕ) :
    (∫ σ, |reading F a σ i| ^ (2*k) ∂(XY.freeState b).toMeasure) ≤
      ((2*k).factorial : ℝ) / (2^k * k.factorial) * C^k := by
  let ν := XY.freeState b
  let c : Site → ℝ := fun _ => a / F.card
  have hc (x : Site) (_ : x ∈ F) : 0 ≤ c x := div_nonneg ha (Nat.cast_nonneg _)
  have he (σ : SpinConfiguration 2) (j : Fin (2 : ℕ+)) :
      weightedSpin F c σ j = reading F a σ j := by
    erw [weightedSpin_apply, reading_apply, Finset.mul_sum]
  have hb := Length.in_band b.property
  have hs := (Mesh.planar_input hb.1 (hb.2.trans Threshold.betaChi_le_critical)).symmetric
  have hw := (Bridge.freeState_opposite hb.1.le).wick hs (by decide) F c hc k
  have hswap := hs.swap_integral F c i 0 (g := fun x => x^(2*k)) (by fun_prop)
  simp only [he] at hw hswap
  have hpow (σ : SpinConfiguration 2) : |reading F a σ i| ^ (2*k) = (reading F a σ i) ^ (2*k) := by
    rw [pow_mul, pow_mul, sq_abs]
  simp only [hpow]
  rw [hswap]
  have h₂ : (∫ σ, (reading F a σ 0)^2 ∂ν.toMeasure) ≤ C := by
    refine (integral_mono
      ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
        (continuous_reading F a)).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
      (((continuous_reading F a).norm.pow 2).integrable_of_hasCompactSupport
        (.of_compactSpace _)) (fun σ => ?_)).trans hC
    change (reading F a σ 0)^2 ≤ ‖reading F a σ‖^2
    rw [← sq_abs (reading F a σ 0)]
    exact pow_le_pow_left₀ (abs_nonneg _) (by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (reading F a σ) 0) 2
  exact hw.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (integral_nonneg fun _ => sq_nonneg _) h₂ k) (by positivity))

theorem moment (ht : Current.BoundedTwist) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (b : Length.Band) (o : Site) (l : ℕ), 1 ≤ l → (l:ℝ)*m b ≤ 1 →
      (∫ σ, ‖reading (offset o l) (1 / leg (XY.freeState b) l) σ‖ ^ (2*k)
        ∂(XY.freeState b).toMeasure) ≤ C := by
  obtain ⟨B,_,hB⟩ := second_full ht
  let M := ((2*k).factorial : ℝ) / (2^k * k.factorial) * B^k
  refine ⟨max 1 ((32:ℝ)^k * (M+M)),le_max_left ..,?_⟩
  intro b o l hl hm
  let F := offset o l
  let ν := XY.freeState b
  let a := 1 / leg ν l
  have ha : 0 ≤ a := div_nonneg zero_le_one (Probe.leg_pos (Length.Return.Active.band b) l).le
  have h (i : Fin 2) : (∫ σ, |reading F a σ i| ^ (2*k) ∂ν.toMeasure) ≤ M :=
    coordinate_moment b F ha (hB b o l hl hm) i k
  have hcont (i : Fin 2) : Continuous fun σ => |reading F a σ i| ^ (2*k) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (continuous_reading F a)).abs.pow _
  have hi (i : Fin 2) := (hcont i).integrable_of_hasCompactSupport (μ := ν.toMeasure)
    (.of_compactSpace _)
  have hsum := integrable_finsetSum Finset.univ (fun i _ => hi i)
  refine (integral_mono (((continuous_reading F a).norm.pow _).integrable_of_hasCompactSupport
    (.of_compactSpace _)) (hsum.const_mul ((32:ℝ)^k)) (fun σ => ?_)).trans ?_
  · refine (pow_le_pow_left₀ (norm_nonneg _) ?_ (2*k)).trans (Plan.Pulse.planar_power _ k)
    exact le_mul_of_one_le_left (norm_nonneg _) (by norm_num)
  · rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i), Fin.sum_univ_two]
    exact (mul_le_mul_of_nonneg_left (add_le_add (h 0) (h 1)) (by positivity)).trans
      (le_max_right ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot
