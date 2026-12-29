module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Box.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Fold.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Fold.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Posterior.Recover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Even.Bounded

/-! A decay of the mirror norms gives a source with decaying predictions,
with one constant for all rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Fold

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Fold
open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal

open Displacement.Odd

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s m : ℕ}
    {X Y : Observable}

open Mesh.Grid (centered)
open Stress.Fixed.Construction.Displacement.Posterior (Local)
open Detect.Displacement.Posterior (Source normMoment)
open WallGate

variable {p A C K B σ : ℝ}

theorem momentRate_of_power
    (ho : Thin.PowerOne σ C K) (ht : Thin.PowerCross σ C K)
    (hσ : 0 < σ) (hC : 0 < C) (hK : 0 < K) (hp : 0 < p) (hp' : p < 2*σ) :
    ∃ n : ℕ, MomentRate p n := by
  obtain ⟨U,hU,k,hk⟩ := Even.signedBounded_of_power ho ht hσ hC hK (le_refl (2*σ))
  exact BoundedRate.moment (k := k) hk hU hp hp'

theorem first_moment_le (hX : Local r X) (ha : normMoment β r 12 X ≤ A) :
    (∫ ω, |X ω| ∂(freeCube β r).toMeasure) ≤ 1 + A := by
  have h₁ := integrable_const (μ := (freeCube β r).toMeasure) (1:ℝ)
  have h₂ := (Detect.Displacement.Posterior.Local.int_pow (β := β) hX) r 12
  refine (integral_mono (hX.bounded.integrable (freeCube β r)).abs (h₁.add h₂) ?_).trans ?_
  · intro ω
    change |X ω| ≤ 1 + |X ω|^12
    rcases le_total |X ω| 1 with hh | hh
    · exact hh.trans (le_add_of_nonneg_right (by positivity))
    · exact (le_self_pow₀ hh (by decide : 12 ≠ 0)).trans (le_add_of_nonneg_left zero_le_one)
  · rw [integral_add' h₁ h₂, integral_const, probReal_univ, one_smul]
    exact add_le_add le_rfl ha

private theorem paid {t : ℕ} (ht : 0 < t)
    (h : (t:ℝ)^p * prediction β X t ≤ C * (r:ℝ)^p) :
    prediction β X t ≤ C * ((r:ℝ)/t)^p := by
  have h₀ : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos h₀ p)
  rw [Real.div_rpow (Nat.cast_nonneg _) h₀.le]
  have := Real.rpow_pos_of_pos h₀ p
  refine h.trans_eq ?_
  field_simp

theorem source_from_mirror (hp : 0 < p) (ht : Current.BoundedTwist)
    (hA : 0 ≤ A) (hB : 0 < B) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ r in atTop, ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)),
        Row β ν →
      ∀ X : Observable, Continuous X → Local r X → normMoment β r 12 X ≤ A →
      (∀ s : ℕ, r ≤ s → mirror ν X s ≤ B * ((r:ℝ)/s)^p) → Source β p K r X := by
  obtain ⟨D,hD,hh⟩ := Detect.transfer ht hp.le
  obtain ⟨C,hC,hc⟩ := WallGate.heatedPinning ht
  let K := 1 + A + ((2:ℝ)^p * (C*(1+A)) + D*(1+A+B))
  have h₀ : 1 + A ≤ K := le_add_of_nonneg_right (by positivity)
  refine ⟨K, by unfold K; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with r hr β ν hν X hXc hX ha hm
  have hr' : 0 < r := by omega
  have hl : 1 ≤ K := (le_add_of_nonneg_right hA).trans h₀
  have ha' := first_moment_le hX ha
  refine ⟨hX,zero_lt_one.trans_le hl,ha.trans ?_,?_⟩
  · exact (le_add_of_nonneg_left zero_le_one).trans
      (h₀.trans (le_self_pow₀ hl (by decide : 12 ≠ 0)))
  intro t hrt
  have ht' : 0 < t := by omega
  apply paid ht'
  by_cases hs : 2*r ≤ t
  · have hu (s : ℕ) (h₁ : 2*r ≤ s) (_ : s ≤ t) :
        (s:ℝ)^p * mirror ν X s ≤ B * (r:ℝ)^p := by
      have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr (by omega)
      refine (mul_le_mul_of_nonneg_left (hm s (by omega)) (by positivity)).trans_eq ?_
      rw [Real.div_rpow (by positivity) hs'.le]
      have := Real.rpow_pos_of_pos hs' p
      field_simp
    have hb := hh β ν hν r t X _ hr' hs hXc hX.depends (by positivity) hu
    have hm' := (prediction_le_integral hr' hX.bounded.1 (hX.bounded.integrable
        (freeCube β _))).trans ha'
    have hk : D*(1+A+B) ≤ K := by
      unfold K
      exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_left (by positivity))
    refine hb.trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hk (by positivity))
    linarith only [mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ D * (r:ℝ)^p)]
  · have hu := (prediction_le_integral ht' hX.bounded.1 (hX.bounded.integrable
      (freeCube β _))).trans
      ((Detect.cube_comparison
          (hc β hν.pos.le hν.le r hr').1 hC hr' hrt hX.bounded hX.depends).trans
        (mul_le_mul_of_nonneg_left ha' hC.le))
    have hh' : (t:ℝ)^p ≤ (2:ℝ)^p * (r:ℝ)^p := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (le_of_not_ge hs)) hp.le
    have hk : (2:ℝ)^p * (C*(1+A)) ≤ K := by
      unfold K
      exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_left (by positivity))
    refine (mul_le_mul hh' hu (prediction_nonneg _ _) (by positivity)).trans ?_
    exact (mul_right_comm _ _ _).trans_le (mul_le_mul_of_nonneg_right hk (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Fold
end
