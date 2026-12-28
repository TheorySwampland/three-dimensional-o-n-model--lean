module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Average

/-! The local average may be evaluated on the three-neighborhood
alone, using the product probabilities of precisely those letters.
Tiles outside the terminal cube do not participate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Sensor

open MeasureTheory ProbabilityTheory StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open UniqueCFT.Report (Law)
local notation "Ω" => SpinConfiguration 2

abbrev LocalWord (A : Type) (n : ℕ) (v : Site) := ↥(rows n v) → A

variable {A : Type} {c : Site} {L n : ℕ} {v : Site}

def pad (a : A) (w : LocalWord A n v) (i : ↥(box n)) :=
  if hi : i ∈ rows n v then w ⟨i,hi⟩ else a

theorem pad_restrict (a : A) (y : Word A n) (i : ↥(box n)) (hi : i ∈ rows n v) :
    pad a ((rows n v).restrict y) i = y i := by
  unfold pad
  rw [dite_eq_left hi]
  rfl

variable [Fintype A] (P : Sensor A c L)

def slice (n : ℕ) (v : Site) (σ : Ω) :=
  Law.array fun i : ↥(rows n v) => P.read σ i.val.val

theorem likelihood_part (v : Site) (y : Word A n) (σ : Ω) :
    Posterior.likelihood (P.restricted y v) 0 σ =
      ∏ i ∈ rows n v, (P.read σ i.val).mass (y i) := by
  rw [Posterior.likelihood,Fintype.sum_prod_type,← Finset.sum_neg_distrib,
    Finset.sum_div,Real.exp_sum,rows,Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hp := (P.read σ i.val).positive (y i)
  have h := Real.log_nonpos hp.le ((P.read σ i.val).le_one (y i))
  by_cases hi : i.val ∈ move v (box 3)
  · have hr (j : Fin 2) : P.restricted y v (i,j) = P.code y (i,j) :=
      ite_eq_left (show i ∈ rows n v from Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
    rw [ite_eq_left hi]
    simp only [Pi.zero_apply,zero_sub,neg_sq,hr,code,Real.sq_sqrt (neg_nonneg.mpr h),
      Fin.sum_univ_two]
    exact Eq.trans (congrArg Real.exp (by ring)) (Real.exp_log hp)
  simp [restricted,rows,hi]

theorem likelihood_slice (a : A) (w : LocalWord A n v) (σ : Ω) :
    Posterior.likelihood (P.restricted (pad a w) v) 0 σ = (P.slice n v σ).mass w := by
  rw [P.likelihood_part,← Finset.prod_coe_sort (rows n v)]
  refine Finset.prod_congr rfl fun i _ => ?_
  change (P.read σ i.val.val).mass (pad a w i.val) = (P.read σ i.val.val).mass (w i)
  unfold pad
  rw [dite_eq_left i.property]

variable [MeasurableSpace A] [MeasurableSingletonClass A]

theorem slice_mass (w : LocalWord A n v) (σ : Ω) :
    ((P.draw n σ).map (rows n v).restrict).real {w} = (P.slice n v σ).mass w := by
  have he : (P.draw n σ).map (rows n v).restrict {w} =
      ENNReal.ofReal ((P.slice n v σ).mass w) := by
    rw [draw,← Measure.infinitePi_eq_pi,Measure.infinitePi_map_restrict,Measure.pi_singleton]
    have hf (i : ↥(rows n v)) :
        P.coin σ i.val.val {w i} = ENNReal.ofReal ((P.read σ i.val.val).mass (w i)) := by
      classical
      simp [coin,UniqueCFT.Observation.finiteLaw,Set.indicator]
    simp_rw [hf]
    exact (ENNReal.ofReal_prod_of_nonneg
      (fun (i : ↥(rows n v)) _ => ((P.read σ i.val.val).positive (w i)).le)).symm
  exact (congrArg ENNReal.toReal he).trans (ENNReal.toReal_ofReal
    ((P.slice n v σ).positive w).le)

theorem average_slice (a : A) (n : ℕ) (v : Site) (σ : Ω) :
    P.average n v σ = ∑ w : LocalWord A n v,
      Posterior.likelihood (P.restricted (pad a w) v) 0 σ * P.localError v (pad a w) σ := by
  let F (w : LocalWord A n v) := P.localError v (pad a w) σ
  have he : P.average n v σ = ∫ w, F w ∂(P.draw n σ).map (rows n v).restrict := by
    rw [integral_map (Finset.measurable_restrict (rows n v)).aemeasurable
      (measurable_of_finite F).aestronglyMeasurable]
    exact integral_congr_ae (.of_forall fun y => congrFun
      (P.localError_word (v := v) (pad_restrict a y)).symm σ)
  rw [he,integral_fintype Integrable.of_finite]
  simp_rw [P.slice_mass,P.likelihood_slice,smul_eq_mul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Sensor
end
