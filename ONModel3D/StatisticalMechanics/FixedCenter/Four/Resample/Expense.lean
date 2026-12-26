module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Resample.Support
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Reload.Result

/-! The expected number of marked edges is the sum of single-edge rejection probabilities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Resample

open Finset MeasureTheory PhaseDiagram Moderate LeeYang
open Four.Stream
open Large.Plane (localRatio)
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ B : ℝ}

open Five.Angular (Flow)
open Leaf (Side)
open scoped ENNReal

variable [Fintype V] [Fintype E] [DecidableEq E]
variable (G : Graph N V E) (t : E → ℝ) {C K R a b : ℝ}

variable {G t}
namespace Valid
variable (h : Valid G t m Δ C R)
include h

omit [DecidableEq E] in
theorem integrable_reject (K : ℝ) (e : E) :
    Integrable (reject G t Δ C K R e) (Tilted.law G t m Δ) := by
  have := h.tilted
  exact (integrable_const (1:ℝ)).mono_nonneg
    (measurable_reject G t C K R m Δ e).aestronglyMeasurable
    (ae_of_all _ fun ω => (reject_le G t C K R h.size e ω).1)
    (ae_of_all _ fun ω => (reject_le G t C K R h.size e ω).2)

theorem integrable_select (K : ℝ) (I : Finset E) :
    Integrable (fun ω => select G t Δ C K R ω I) (Tilted.law G t m Δ) := by
  have := h.tilted
  have hp := plan G t C K R h.size m
  exact (integrable_const (1:ℝ)).mono_nonneg
    (hp.measurable I).aestronglyMeasurable
    (ae_of_all _ fun ω => hp.nonneg ω I) (ae_of_all _ fun ω => hp.le_one ω I)

theorem count (K : ℝ) :
    (∫ z, Reload.count z ∂joint G t m Δ C K R) =
      ∑ e, ∫ x, reject G t Δ C K R e x ∂Tilted.law G t m Δ := by
  rw [joint,Reload.integral_joint h.center h.cutoff (plan G t C K R h.size m)
    h.tilt (h.integrable_count K),
    ← integral_finsetSum _ (fun e _ => h.integrable_reject K e)]
  simp_rw [← sum_card G t C K R h.size]
  rw [integral_finsetSum _ (fun I _ => (h.integrable_select K I).mul_const _)]
  refine sum_congr rfl fun I _ => ?_
  have := Fill.refill_probability G (zero_lt_one.trans_le h.center)
    (lt_of_lt_of_le (by norm_num) h.cutoff) I
  rw [Tilted.integral G t h.size]
  simp only [Reload.count,integral_const,probReal_univ,one_smul,mul_assoc]

theorem count_le {τ : ℝ}
    (hp : ∀ e, (∫ x, reject G t Δ C K R e x ∂Tilted.law G t m Δ) ≤ τ) :
    (∫ z, Reload.count z ∂joint G t m Δ C K R) ≤ Fintype.card E * τ := by
  rw [h.count,← card_univ,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum (fun e _ => hp e)

theorem entropy [DecidableEq V] (hd : Fill.Degree G) (K a : ℝ) :
    Shift.Entropy (law G t m Δ C K R) (G.law m Δ)
      (Tilted.gain G (fun e => 2*t e) + (Fill.cost G.β * (1+C) + a) *
        (∫ z, Reload.count z ∂joint G t m Δ C K R) + Fintype.card E * Real.exp (-a)) :=
  Reload.entropy hd h.center h.cutoff (plan G t C K R h.size m) h.tilt a

theorem square [DecidableEq V] (hd : Fill.Degree G) (K : ℝ)
    {F : World N V E m → ℝ} (hm : Measurable F)
    (hi : Integrable (fun x => F x ^ 2) (G.law m Δ)) :
    Integrable F (law G t m Δ C K R) ∧
    (∫ x, |F x| ∂law G t m Δ C K R) ≤
      Reload.factor G C (Tilted.gain G (fun e => 2*t e)) *
        Real.sqrt (∫ x, F x ^ 2 ∂G.law m Δ) :=
  Reload.square hd h.center h.cutoff (plan G t C K R h.size m) h.tilt hm hi

end Valid

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Resample
end
