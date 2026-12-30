module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Boundary.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Refinement.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! In the complementary sum a window wholly to either side
cancels exactly. It suffices to count indices above a cover of
the boundary, and to bound local readings in those windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Boundary

open Finset
open Refined.Valuation

variable {ι : Type*} [DecidableEq ι]
    {p q : Grid ι} {a : Strips ι} {i j : ι} {S T U E A B X : Finset ι}
    {f g : Finset ι → ℝ} {d k l : ℕ}

variable {w : Window} {r : ℝ}

open Refined.Refinement (Ignores)

variable [Fintype ι]

def crosses (p : Grid ι) (E X : Finset ι) (w : Window) : Prop :=
  (keep p w E ∩ X).Nonempty ∧ (keep p w Eᶜ ∩ X).Nonempty

def active (p : Grid ι) (E X : Finset ι) : Finset Window := by
  classical
  exact (windows p).filter (crosses p E X)

def contribution (p : Grid ι) (f : Finset ι → ℝ) (E : Finset ι) (w : Window) :=
  f (keep p w E) + f (keep p w Eᶜ) - f (keep p w ∅) - f (keep p w univ)

theorem mem_active : w ∈ active p E X ↔ w ∈ windows p ∧ crosses p E X w :=
  by classical exact mem_filter

theorem missed (h : ¬ (keep p w E ∩ X).Nonempty) (hf : Ignores X f) :
    f (keep p w E) = f (keep p w ∅) ∧ f (keep p w Eᶜ) = f (keep p w univ) := by
  have he (i : ι) (hi : i ∈ X) (hw : i ∈ keep p w {i}) : i ∉ E :=
    fun he => h ⟨i,mem_inter.mpr ⟨keep_mem.mpr ⟨he,hw⟩,hi⟩⟩
  constructor <;> apply hf.eq <;> ext i
  · rw [mem_inter,mem_inter,keep_mem,keep_mem (S := ∅)]
    exact ⟨fun hl => (he i hl.2 hl.1.2 hl.1.1).elim,fun hr => (notMem_empty i hr.1.1).elim⟩
  rw [mem_inter,mem_inter,keep_mem,keep_mem (S := univ),mem_compl]
  exact ⟨fun hl => ⟨⟨mem_univ _,hl.1.2⟩,hl.2⟩,fun hr =>
    ⟨⟨he i hr.2 hr.1.2,hr.1.2⟩,hr.2⟩⟩

theorem outside (h : ¬crosses p E X w) (hf : Ignores X f) :
    contribution p f E w = 0 := by
  by_cases he : (keep p w E ∩ X).Nonempty
  · obtain ⟨hl,hr⟩ := missed (fun hm => h ⟨he,hm⟩) hf
    rw [compl_compl] at hr
    rw [contribution,hl,hr]
    ring
  obtain ⟨hl,hr⟩ := missed he hf
  rw [contribution,hl,hr]
  ring

theorem boundary (p : Grid ι) (E : Finset ι) (hf : Ignores X f) :
    edge (p.project f) E = ∑ w ∈ active p E X, sign w * contribution p f E w := by
  have he : active p E X ⊆ windows p := fun _ h => (mem_active.mp h).1
  rw [sum_subset he (fun i hi h => by
    rw [outside (fun ho => h (mem_active.mpr ⟨hi,ho⟩)) hf,mul_zero])]
  simp only [edge_eq,expand,contribution,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]

variable {K : Finset (ℕ × ℕ × ℕ)}

def Covers (p : Grid ι) (E X : Finset ι) (K : Finset (ℕ × ℕ × ℕ)) (d : ℕ) : Prop :=
  ∀ i ∈ E, i ∈ X → ∀ j ∈ Eᶜ, j ∈ X → ¬p.separated i j → ∃ k ∈ K, nearby p k d i

theorem Covers.card (h : Covers p E X K d) :
    (active p E X).card ≤ K.card * (4*d+5)^3 := by
  have he : active p E X ⊆ K.biUnion (fun k => localList k d) := by
    intro w hw
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := (mem_active.mp hw).2
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hi
    obtain ⟨h₃,h₄⟩ := mem_inter.mp hj
    obtain ⟨k,hk,hl⟩ := h i (keep_subset _ _ _ h₁) h₂ j (keep_subset _ _ _ h₃) h₄ (close h₁ h₃)
    exact mem_biUnion.mpr ⟨k,hk,local_of_keep h₁ hl⟩
  refine (card_le_card he).trans (card_biUnion_le_card_mul _ _ _ ?_)
  exact fun _ _ => card_localList _ _

theorem bound (h : Covers p E X K d) (hf : Ignores X f) (hr : 0 ≤ r)
    (hb : ∀ w, crosses p E X w → ∀ T ∈ ({E,Eᶜ,∅,univ} : Finset (Finset ι)),
      |f (keep p w T)| ≤ r) :
    |edge (p.project f) E| ≤ K.card * ((4*d+5 : ℕ):ℝ)^3 * (4*r) := by
  rw [boundary _ _ hf]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans (b := ∑ _ ∈ active p E X, (4*r))
  · refine sum_le_sum fun w hw => ?_
    have he := hb w (mem_active.mp hw).2
    rw [abs_mul,abs_sign,one_mul,contribution,abs_le]
    have h₁ := abs_le.mp (he E (by simp))
    have h₂ := abs_le.mp (he Eᶜ (by simp))
    have h₃ := abs_le.mp (he ∅ (by simp))
    have h₄ := abs_le.mp (he univ (by simp))
    constructor <;> linarith only [h₁,h₂,h₃,h₄]
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.card) (by linarith only [hr])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Boundary
