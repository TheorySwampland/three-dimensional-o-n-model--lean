module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.PairRow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Moment.Second
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! A second moment of one bond at one radius from its predictions at the
smaller radii. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion

open Critical Finset MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Stress
open Stress.Fixed hiding gibbsAverage gibbsAverage_finite
open Stress.Fixed.Shell (mirror)
open Detect (Row freeCube prediction)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology

variable {μ : ProbabilityMeasure (SpinConfiguration 2)} {β a q C N : ℝ} {d : Fin 3}

/-- The scale of the critical unit below a given radius. -/
theorem power_step {P : ℕ → ℝ}
    (h : ∀ r R : ℕ, 0 < r → r ≤ R → P r ≤ C * ((R:ℝ)/r)^a * P R) {r R : ℕ} (hr : 0 < r)
    (hR : r ≤ R) : (r:ℝ)^q * P r ≤ C * ((r:ℝ)/R)^(q-a) * ((R:ℝ)^q * P R) := by
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have hR' : (0:ℝ) < R := hr'.trans_le (Nat.cast_le.mpr hR)
  refine (mul_le_mul_of_nonneg_left (h r R hr hR) (by positivity)).trans_eq ?_
  rw [Real.rpow_sub (by positivity),Real.div_rpow hr'.le hR'.le,Real.div_rpow hr'.le hR'.le,
    Real.div_rpow hR'.le hr'.le]
  have h₁ : (0:ℝ) < (r:ℝ)^a := by positivity
  have h₂ : (0:ℝ) < (R:ℝ)^a := by positivity
  have h₃ : (0:ℝ) < (R:ℝ)^q := by positivity
  field_simp

theorem prediction_two (μ : ProbabilityMeasure (SpinConfiguration 2)) (d : Fin 3) (β : ℝ) {n : ℕ}
    (hn : 0 < n) : prediction β (centered μ d) n ≤ 2 := by
  have hi : Integrable (centered μ d) (freeCube β n).toMeasure :=
    (centered_continuous μ d).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (Detect.prediction_le_integral hn (centered_continuous μ d).measurable hi).trans ?_
  have h := integral_mono (μ := (freeCube β n).toMeasure) hi.abs (integrable_const (2:ℝ))
    (centered_bound μ d)
  simpa only [integral_const,probReal_univ,one_smul] using h

/-- Second moments of the bond at one radius from first moments at smaller
radii. -/
theorem bond_factor {P : ℕ → ℝ} (hC : 1 ≤ C) (hP : ∀ j, 0 < P j)
    (hu : ∀ r R : ℕ, 0 < r → r ≤ R → P r ≤ C * ((R:ℝ)/r)^a * P R)
    {r₀ D : ℕ} {B : ℝ} (hr₀ : 0 < r₀) (hB : 0 < B)
    (hs : ∀ r n : ℕ, r₀ ≤ r → D*r ≤ n → ∀ (X : Observable) (K : ℝ), 0 < K →
      Construction.Displacement.Posterior.Local r X → (∀ σ, |X σ| ≤ K) →
      (∀ s : ℕ, r ≤ s → s ≤ n → prediction β X s ≤ K * ((r:ℝ)/s)^a) →
        ∫ σ, Detect.gibbsAverage β (box (n-1)) X σ^2 ∂(freeCube β n).toMeasure ≤
          (B * (K * ((r:ℝ)/n)^a))^2)
    {l : ℕ} (hl : D*r₀ ≤ l) (hl' : r₀ ≤ l) (hN : 2 ≤ N * P r₀)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ l → prediction β (centered μ d) j ≤ N * P j) :
    Factor β (centered μ d) l (B * C * (N * P l)) := by
  have hr' : (0:ℝ) < r₀ := Nat.cast_pos.mpr hr₀
  have hl₀ : (0:ℝ) < l := hr'.trans_le (Nat.cast_le.mpr hl')
  have hN' : 0 < N := pos_of_mul_pos_left (zero_lt_two.trans_le hN) (hP r₀).le
  have hp := hP l
  let K := N * (C * ((l:ℝ)/r₀)^a * P l)
  have hK : 2 ≤ K := hN.trans (mul_le_mul_of_nonneg_left (hu r₀ l hr₀ hl') hN'.le)
  have hratio (s : ℕ) (hs : 0 < s) : ((l:ℝ)/r₀)^a * ((r₀:ℝ)/s)^a = ((l:ℝ)/s)^a := by
    have hs' : (0:ℝ) < s := Nat.cast_pos.mpr hs
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  have hh := hs r₀ l le_rfl hl (centered μ d) K (zero_lt_two.trans_le hK)
    ⟨.of_continuous (centered_continuous μ d),dependsOn_box_mono hr₀ (centered_depends μ d)⟩
    (fun σ => (centered_bound μ d σ).trans hK) (fun s hs hsl => by
      refine (h s (by omega) hsl).trans ((mul_le_mul_of_nonneg_left (hu s l (by omega) hsl)
        hN'.le).trans_eq ?_)
      unfold K
      rw [← hratio s (by omega)]
      ring)
  refine ⟨by omega,by positivity,centered_continuous μ d,
    dependsOn_box_mono (by omega) (centered_depends μ d),hh.trans_eq ?_⟩
  congr 1
  unfold K
  have h₁ : ((l:ℝ)/r₀)^a * ((r₀:ℝ)/l)^a = 1 := by
    rw [hratio l (by omega),div_self hl₀.ne',Real.one_rpow]
  linear_combination B * N * C * P l * h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion
