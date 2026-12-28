module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail.Window
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Grid.Iteration
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integrate the dyadic cell split against an arbitrary positive
field path functional. The mass of a pair of field ends need not be
bounded. Only its single-site time enters at the bottom scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average

open NonGaussian NonGaussian.Encounter NonGaussian.NearLeg NonGaussian.Relative
open MeasureTheory
open scoped Classical

variable {V : Type} {P : Site → V} {μ : Trail.Weight V →ₗ[ℝ] ℝ}
    {A B : Finset Site} {m l L n j i : ℕ} {t o : Site}

def moment (μ : Trail.Weight V →ₗ[ℝ] ℝ) (P : Site → V) (B : Finset Site) (k : ℕ) :=
  μ (Trail.duration B P ^ k)

/-- Sum over labeled tuples before conditioning on separation. -/
def spaced (μ : Trail.Weight V →ₗ[ℝ] ℝ) (P : Site → V) (B : Finset Site)
    (m l : ℕ) (t : Site) :=
  ∑ x : Fin m → ↥B, if separated l x ∧ ∀ i, (l:ℝ) ≤ dist (x i).val t then
    μ (∏ i, Trail.time (P (x i).val)) else 0

theorem moment_one (μ : Trail.Weight V →ₗ[ℝ] ℝ) (P : Site → V) (B : Finset Site) :
    moment μ P B 1 = ∑ x ∈ B, μ (Trail.time (P x)) := by
  rw [moment,pow_one,Trail.duration,map_sum]

theorem duration_le (P : Site → V) (B : Finset Site) (q : Trail.Radius V) :
    Trail.duration B P q ≤ B.card := by
  rw [Trail.duration,ContinuousMap.sum_apply]
  refine (Finset.sum_le_sum fun x _ => show Trail.time (P x) q ≤ 1 from Trail.time_le _ q).trans ?_
  simp

theorem bottom (hμ : Monotone μ) (hm : 0 < m) (B : Finset Site) (P : Site → V) :
    moment μ P B m ≤ (B.card:ℝ)^(m-1) * moment μ P B 1 := by
  have h : Trail.duration B P ^ m ≤ ((B.card:ℝ)^(m-1)) • Trail.duration B P := by
    intro q
    change (Trail.duration B P ^ m) q ≤ (((B.card:ℝ)^(m-1)) • Trail.duration B P) q
    rw [ContinuousMap.pow_apply,ContinuousMap.smul_apply,smul_eq_mul]
    have hp : 0 ≤ Trail.duration B P q := Trail.duration_nonneg B P q
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hp (duration_le P B q) (m-1)) hp)
    rw [← pow_succ,Nat.sub_add_cancel hm]
  simpa only [moment,pow_one,map_smul,smul_eq_mul] using hμ h

private def select (P : Site → V) (B : Finset Site) (m l : ℕ) (t : Site) : Trail.Weight V :=
  ∑ x : Fin m → ↥B, if separated l x ∧ ∀ i, (l:ℝ) ≤ dist (x i).val t then
    ∏ i, Trail.time (P (x i).val) else 0

private theorem select_apply (P : Site → V) (B : Finset Site)
    (m l : ℕ) (t : Site) (q : Trail.Radius V) :
    select P B m l t q = NearLeg.tuples B m l (away l t fun x => Trail.time (P x) q) := by
  rw [select,ContinuousMap.sum_apply,NearLeg.tuples]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hs : separated l x
  · by_cases hd : ∀ i, (l:ℝ) ≤ dist (x i).val t
    · simp [hs,hd,away,ContinuousMap.prod_apply]
    simp only [hs,hd,and_false,ite_false,ite_true,ContinuousMap.zero_apply]
    push Not at hd
    obtain ⟨i,hi⟩ := hd
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [away,hi])).symm
  simp [hs]

theorem split_time (hμ : Monotone μ) (hL : 1 ≤ L) (hl : 1 ≤ l) (hm : 0 < m)
    (o t : Site) (P : Site → V) :
    moment μ P (cube o (L*(2*l))) m ≤
      penalty m * (∑ u : Fin 3 → Fin L, moment μ P (cell o (2*l) u) m) +
      4^m * spaced μ P (cube o (L*(2*l))) m l t := by
  let B := cube o (L*(2*l))
  have h : Trail.duration B P ^ m ≤
      penalty m • (∑ u : Fin 3 → Fin L, Trail.duration (cell o (2*l) u) P ^ m) +
      ((4:ℝ)^m) • select P B m l t := by
    intro q
    change (Trail.duration B P ^ m) q ≤ (penalty m • (∑ u : Fin 3 → Fin L,
      Trail.duration (cell o (2*l) u) P ^ m) + ((4:ℝ)^m) • select P B m l t) q
    simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,
      ContinuousMap.sum_apply,ContinuousMap.pow_apply,select_apply,Trail.duration]
    exact Relative.split hL hl hm (o := o) (f := fun x => Trail.time (P x) q)
      (fun x _ => Trail.time_nonneg _ q) t
  have hs : μ (select P B m l t) = spaced μ P B m l t := by
    rw [select,map_sum,spaced]
    exact Finset.sum_congr rfl fun _ _ => by split <;> simp
  simpa only [map_add,map_smul,map_sum,smul_eq_mul,hs,moment] using hμ h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average
end
