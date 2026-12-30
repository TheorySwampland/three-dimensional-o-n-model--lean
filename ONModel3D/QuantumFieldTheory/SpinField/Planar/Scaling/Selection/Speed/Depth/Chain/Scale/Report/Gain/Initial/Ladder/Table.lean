module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Wash.Split
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Hidden words together with their reports. Given the spins the cells
are independent, also after the reports on a smaller box are known. The
mean of a reading of some cells then only depends on the spins there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder

open MeasureTheory StatisticalMechanics
open Recovery.Letter (Sensor Word)
open Stress.Fixed.Construction.Mesh.Root
open Block (region)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {W B : Type} [Fintype W] [Fintype B] {c : Site} {L n N : ℕ}

/-- The hidden word and the report of every cell of a box. -/
abbrev Table (W B : Type) (N : ℕ) := ↥(box N) → W × B

def report (h : box n ⊆ box N) (z : Table W B N) : Word B n := fun i => (z ⟨i.val,h i.property⟩).2

variable (Q : Sensor W c L) (κ : Site → Level W B)

def cellLaw (σ : Ω) (i : Site) (a : W × B) : ℝ := (Q.read σ i).mass a.1 * (κ i).prob a.1 a.2

/-- The law of a cell after the reports η are known. -/
def given (η : Word B n) (σ : Ω) (i : Site) (a : W × B) : ℝ :=
  if h : i ∈ box n then
    if a.2 = η ⟨i,h⟩ then cellLaw Q κ σ i a / ((through Q κ).read σ i).mass (η ⟨i,h⟩) else 0
  else cellLaw Q κ σ i a

theorem cellLaw_nonneg (σ : Ω) (i : Site) (a : W × B) : 0 ≤ cellLaw Q κ σ i a :=
  mul_nonneg ((Q.read σ i).positive a.1).le ((κ i).nonneg _ _)

theorem given_nonneg (η : Word B n) (σ : Ω) (i : Site) (a : W × B) : 0 ≤ given Q κ η σ i a := by
  unfold given
  split_ifs
  · exact div_nonneg (cellLaw_nonneg Q κ σ i a) (((through Q κ).read σ i).positive _).le
  · exact le_rfl
  · exact cellLaw_nonneg Q κ σ i a

theorem given_total (η : Word B n) (σ : Ω) (i : Site) : ∑ a, given Q κ η σ i a = 1 := by
  rw [Fintype.sum_prod_type]
  by_cases h : i ∈ box n
  · simp only [given,dite_eq_left h,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
      cellLaw]
    rw [← Finset.sum_div]
    exact div_self (((through Q κ).read σ i).positive _).ne'
  · simp only [given,dite_eq_right h,cellLaw,← Finset.mul_sum,(κ i).total,mul_one,
      (Q.read σ i).total]

theorem given_congr {η : Word B n} {σ τ : Ω} {i : Site}
    (h : ∀ x ∈ Block.tile c L i, σ x = τ x) : given Q κ η σ i = given Q κ η τ i := by
  have hq : Q.read σ i = Q.read τ i := by
    ext a
    exact Q.support i a h
  funext a
  simp only [given,cellLaw,through,hq]

theorem given_measurable (η : Word B n) (i : Site) (a : W × B) :
    Measurable fun σ => given Q κ η σ i a := by
  have hc : Measurable fun σ => cellLaw Q κ σ i a := (Q.measurable i a.1).mul_const _
  unfold given
  split_ifs with h h'
  · exact hc.div ((through Q κ).measurable i _)
  · exact measurable_const
  · exact hc

/-- The mean of a reading of the table, given the spins and the reports η. -/
def tableMean (η : Word B n) (F : Table W B N → ℝ) (σ : Ω) : ℝ :=
  ∑ z : ↥(box N) → W × B, (∏ i, given Q κ η σ i.val (z i)) * F z

theorem tableMean_measurable (η : Word B n) (F : Table W B N → ℝ) :
    Measurable (tableMean Q κ η F) :=
  Finset.measurable_sum _ fun z _ => (Finset.measurable_prod _ fun i _ =>
    given_measurable Q κ η i.val (z i)).mul_const _

theorem tableMean_abs (η : Word B n) {F : Table W B N → ℝ} (hF : ∀ z, |F z| ≤ 1) (σ : Ω) :
    |tableMean Q κ η F σ| ≤ 1 := by
  have hp (z : Table W B N) : 0 ≤ ∏ i, given Q κ η σ i.val (z i) :=
    Finset.prod_nonneg fun i _ => given_nonneg Q κ η σ i.val (z i)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun z _ => ?_).trans_eq
    ((Fintype.prod_sum fun (i : ↥(box N)) a => given Q κ η σ i.val a).symm.trans
      (Finset.prod_eq_one fun i _ => given_total Q κ η σ i.val)))
  rw [abs_mul,abs_of_nonneg (hp z)]
  exact mul_le_of_le_one_right (hp z) (hF z)

theorem tableMean_depends (η : Word B n) {F : Table W B N → ℝ} {S : Set Site}
    (hF : ReadsOn (fun i : ↥(box N) => i.val ∈ S) F) {σ τ : Ω}
    (h : ∀ i ∈ S, ∀ x ∈ Block.tile c L i, σ x = τ x) :
    tableMean Q κ η F σ = tableMean Q κ η F τ :=
  mean_congr (S := fun i : ↥(box N) => i.val ∈ S) (m := fun i : ↥(box N) => given Q κ η σ i.val)
    (m' := fun i : ↥(box N) => given Q κ η τ i.val) (fun i => given_total Q κ η σ i.val)
    (fun i => given_total Q κ η τ i.val) hF fun i hi => given_congr Q κ (h i.val hi)

theorem tableMean_mul (η : Word B n) {F H : Table W B N → ℝ} {S : Set Site}
    (hF : ReadsOn (fun i : ↥(box N) => i.val ∈ S) F)
    (hH : ReadsOn (fun i : ↥(box N) => ¬ i.val ∈ S) H) (σ : Ω) :
    tableMean Q κ η (fun z => F z * H z) σ = tableMean Q κ η F σ * tableMean Q κ η H σ :=
  mean_mul (S := fun i : ↥(box N) => i.val ∈ S) (m := fun i : ↥(box N) => given Q κ η σ i.val)
    (fun i => given_total Q κ η σ i.val) hF hH

/-- Sort the tables by their reports on the smaller box. -/
theorem table_sum (h : box n ⊆ box N) (σ : Ω) (F : Table W B N → ℝ) :
    (∑ z : Table W B N, (∏ i, cellLaw Q κ σ i.val (z i)) * F z) =
      ∑ η : Word B n, (through Q κ).weight η σ * tableMean Q κ η F σ := by
  unfold tableMean
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single (report h z)]
  · rw [← mul_assoc]
    congr 1
    let g (i : Site) : ℝ := if hi : i ∈ box n then
      ((through Q κ).read σ i).mass (report h z ⟨i,hi⟩) else 1
    have h₁ : (through Q κ).weight (report h z) σ = ∏ i : ↥(box N), g i.val := by
      rw [Finset.prod_coe_sort (box N) g,← Finset.prod_subset h fun i _ hi => dite_eq_right hi,
        ← Finset.prod_coe_sort (box n) g]
      refine Finset.prod_congr rfl fun i _ => ?_
      change _ = dite _ _ _
      rw [dite_eq_left i.property]
    rw [h₁,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i.val ∈ box n
    · have he : (z i).2 = report h z ⟨i.val,hi⟩ := rfl
      simp only [g,given,dite_eq_left hi,ite_eq_left he]
      exact (mul_div_cancel₀ _ (((through Q κ).read σ i.val).positive _).ne').symm
    · simp only [g,given,dite_eq_right hi,one_mul]
  · intro η _ hη
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hη
    have hz : given Q κ η σ i.val (z ⟨i.val,h i.property⟩) = 0 := by
      unfold given
      rw [dite_eq_left i.property]
      exact ite_eq_right fun he => hi he.symm
    rw [Finset.prod_eq_zero (Finset.mem_univ (⟨i.val,h i.property⟩ : ↥(box N))) hz,zero_mul,mul_zero]
  · exact fun hn => (hn (Finset.mem_univ _)).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder
end
