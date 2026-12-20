module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Telescope
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Ensemble

/-! A table of translated windows. Identify the abstract mass,
the observations and the transverse kernel of the random-subset
argument with the finite periodic spin integrals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped ENNReal NNReal Topology
open Charge
open scoped InnerProductSpace

variable {N : ℕ+} {i j : Fin N}

variable {T α : Type} {k : ℕ} {g : Weight T i j}

abbrev Table (α T : Type) (i j : Fin N) (k : ℕ) := α → Fin k → Leg T i j

namespace Table

variable (P : Table α T i j k)

def site (x : α) (t : Fin k) : T := (P x t).pos

def added (S : Finset α) : Weight T i j := ∏ x ∈ S, fullWeight (P x)

def active (g : Weight T i j) (S : Finset α) : Weight T i j := g * P.added S

theorem admissible_added (S : Finset α) : IsChargeWeight i j (P.added S) :=
  admissible_prod _ _ fun _ _ => admissible_full _

theorem admissible_active (hg : IsChargeWeight i j g) (S : Finset α) :
    IsChargeWeight i j (P.active g S) := admissible_mul hg (P.admissible_added S)

theorem active_empty (g : Weight T i j) : P.active g ∅ = g := by
  rw [active,added,Finset.prod_empty,mul_one]

theorem active_insert [DecidableEq α] (g : Weight T i j) {x : α} {S : Finset α} (hx : x ∉ S) :
    P.active g (insert x S) = P.active g S * fullWeight (P x) := by
  rw [active,active,added,added,Finset.prod_insert hx,mul_comm (fullWeight _),mul_assoc]

variable [AddCommGroup T] [Fintype T] (β : ℝ) (q : Site →+ T)

def ratio (g : Weight T i j) (S : Finset α) : ℝ := avg β q g (multiplier (P.added S))

def reading (g : Weight T i j) (x : α) (S : Finset α) : ℝ :=
  avg β q (P.active g S) (multiplier (fullWeight (P x)))

def pair (g : Weight T i j) (u v : T) (S : Finset α) : ℝ :=
  kernel β q (P.active g S) u v

theorem ratio_eq (g : Weight T i j) (S : Finset α) :
    P.ratio β q g S = chargePartition β q i j (P.active g S) / chargePartition β q i j g :=
  avg_multiplier β q g _

theorem ratio_pos (hg : IsChargeWeight i j g) (S : Finset α) : 0 < P.ratio β q g S := by
  rw [ratio_eq]
  exact div_pos ((P.admissible_active hg S).partition_pos β q) (hg.partition_pos β q)

theorem ratio_empty (hg : IsChargeWeight i j g) : P.ratio β q g ∅ = 1 := by
  rw [ratio_eq,active_empty,div_self (hg.partition_pos _ _).ne']

theorem reading_bounds (hg : IsChargeWeight i j g) (x : α) (S : Finset α) :
    small k ≤ P.reading β q g x S ∧ P.reading β q g x S ≤ large k :=
  avg_full_bounds β q (P.admissible_active hg S) (P x)

theorem ratio_insert [DecidableEq α] (hg : IsChargeWeight i j g)
    {x : α} {S : Finset α} (hx : x ∉ S) :
    P.ratio β q g (insert x S) = P.ratio β q g S * P.reading β q g x S := by
  rw [ratio_eq,active_insert _ _ hx,partition_mul _ _ (P.admissible_active hg S),
    ratio_eq,reading]
  ring

theorem insertion [DecidableEq α] (hg : IsChargeWeight i j g) (A : Finset α) :
    InsertionBound A (P.ratio β q g) (large k) := by
  intro x _ S _ hx
  rw [P.ratio_insert β q hg hx,mul_comm]
  exact mul_le_mul_of_nonneg_right (P.reading_bounds β q hg x S).2 (P.ratio_pos β q hg S).le

theorem reading_insert [DecidableEq α] (hp : PositivePairs β q i j)
    (hc : CovarianceBound β q i j) (hg : IsChargeWeight i j g)
    (z : α) {x : α} {S : Finset α} (hx : x ∉ S) :
    P.reading β q g z (insert x S) - P.reading β q g z S ≤
      insertionRate k * interaction P.site (P.pair β q g) z x S := by
  rw [reading,reading,P.active_insert _ hx]
  exact le_of_abs_le (hc.insert_window hp (P.admissible_active hg S) (P z) (P x))

theorem mass_eq (hg : IsChargeWeight i j g) (A : Finset α) (s : ℝ) :
    mass A (P.ratio β q g) s =
      avg β q g (fun η => ∏ x ∈ A, (1 + s * multiplier (fullWeight (P x)) η)) := by
  let F (S : Finset α) (η : PeriodicConfig N T) := s^S.card * multiplier (P.added S) η
  have he (η : PeriodicConfig N T) :
      (∏ x ∈ A, (1 + s * multiplier (fullWeight (P x)) η)) =
        ∑ S ∈ A.powerset, F S η := by
    rw [Finset.prod_one_add]
    simp only [F,added,multiplier_prod,Finset.prod_mul_distrib,Finset.prod_const]
  simp only [he]
  rw [avg_sum β q hg _ F (fun S _ =>
    (continuous_multiplier (P.admissible_added S)).const_mul _)]
  simp only [F,avg_const_mul,mass,ratio]

theorem pressure [DecidableEq α] (hp : PositivePairs β q i j)
    (hc : CovarianceBound β q i j) (hg : IsChargeWeight i j g)
    {R h δ : ℝ} {A : Finset α} (ha : ∀ t, Set.InjOn (fun x => P.site x t) (A : Set α))
    (hw : WardBound A P.site (P.pair β q g) h R)
    (hR : 0 ≤ R) (hh : 0 < h) (hd : 0 < δ) (hδ : δ ≤ activityRadius (large k) R k) :
    mass A (P.ratio β q g) (δ*h) ≤ Real.exp (δ*h * (∑ z ∈ A, P.reading β q g z ∅) +
      pressureRate (large k) (insertionRate k) k * δ^2 * h * A.card) :=
  hw.pressure ha (fun u v U _ => hp.nonneg (P.admissible_active hg U) u v)
    (P.insertion β q hg A) (fun U _ => P.ratio_pos β q hg U) (P.ratio_empty β q hg)
    (fun x _ U _ => (small_pos k).le.trans (P.reading_bounds β q hg x U).1)
    (fun _ _ _ _ hx => P.ratio_insert β q hg hx)
    (fun z _ _ _ _ _ hx => P.reading_insert β q hp hc hg z hx)
    (large_pos _).le hR (insertionRate_nonneg _) hh hd hδ

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
end
