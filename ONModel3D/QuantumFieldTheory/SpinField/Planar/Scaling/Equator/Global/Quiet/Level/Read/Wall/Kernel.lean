module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Wall.Expense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Chance.Gain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A prediction gives the log of a normalized density for new spins
after a fixed record. Replacing the true conditional density costs
one likelihood ratio even for a product of many predictions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall

open MeasureTheory Finset Real
open Prior.Volume Prior.Sheet
open Plane (sample)

variable {J S U V : Finset Site} {f g : Config → ℝ} {m : ℕ}

structure Predicts (J U : Finset Site) (f : Config → ℝ) : Prop where
  continuous : Continuous f
  support : DependsOn f ((J ∪ U : Finset Site) : Set Site)
  one : ∀ x, mean J (fun y => exp (f y)) x = 1

namespace Predicts

theorem density_support (h : Predicts J U f) :
    DependsOn (fun y => exp (f y)) ((J ∪ U : Finset Site) : Set Site) :=
  fun _ _ he => congrArg exp (h.support he)

theorem extend (h : Predicts J U f) (hs : J ⊆ S) (hd : Disjoint S U) :
    Predicts S U f := by
  have he : S ∩ (J ∪ U) = J := by
    rw [inter_union_distrib_left,inter_eq_right.mpr hs,disjoint_iff_inter_eq_empty.mp hd,
      union_empty]
  refine ⟨h.continuous,h.support.mono (coe_subset.mpr (union_subset_union hs (Subset.refl _))),
    fun x => ?_⟩
  rw [mean_inter h.density_support,he,h.one]

theorem append (h : Predicts J U f) (k : Predicts (J ∪ U) V g) :
    Predicts J (U ∪ V) (fun x => f x + g x) := by
  refine ⟨h.continuous.add k.continuous,?_,fun x => ?_⟩
  · rw [← union_assoc]
    exact fun _ _ he => congrArg₂ (· + ·)
      (h.support (fun i hi => he i (mem_union_left _ hi))) (k.support he)
  have hc : Continuous (fun y => exp (f y + g y)) := continuous_exp.comp
    (h.continuous.add k.continuous)
  have he : mean (J ∪ U) (fun y => exp (f y + g y)) = fun y => exp (f y) := by
    funext z
    simp only [exp_add,mean_mul h.density_support,k.one,mul_one]
  rw [← mean_mean hc (subset_union_left (s₁ := J) (s₂ := U)),he,h.one]

theorem empty (J : Finset Site) : Predicts J ∅ (fun _ => 0) :=
  ⟨continuous_const,fun _ _ _ => rfl,fun _ => by simp [mean]⟩

theorem combine {ι : Type*} (s : Finset ι) {T : ι → Finset Site} {q : ι → Config → ℝ}
    (hd : (s : Set ι).PairwiseDisjoint T) (hj : ∀ i ∈ s, Disjoint J (T i))
    (h : ∀ i ∈ s, Predicts J (T i) (q i)) :
    Predicts J (s.biUnion T) (fun x => ∑ i ∈ s, q i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using empty J
  | insert i s hi ih =>
    have hds : (s : Set ι).PairwiseDisjoint T := by
      intro j hj k hk hjk
      exact hd (mem_insert_of_mem hj) (mem_insert_of_mem hk) hjk
    have h₁ := ih hds
      (fun j hj' => hj j (mem_insert_of_mem hj')) (fun j hj' => h j (mem_insert_of_mem hj'))
    have h₂ : Disjoint (J ∪ s.biUnion T) (T i) := disjoint_union_left.mpr
      ⟨hj i (mem_insert_self ..),(disjoint_biUnion_left ..).mpr fun j hj =>
        hd (mem_insert_of_mem hj) (mem_insert_self ..) (by rintro rfl; contradiction)⟩
    rw [biUnion_insert,union_comm (T i)]
    simp only [sum_insert hi,add_comm (q i _)]
    exact h₁.append ((h i (mem_insert_self ..)).extend subset_union_left h₂)

end Predicts

def kernel (m : ℕ) (J U : Finset Site) (x : Config) :=
  mark m (J ∪ U) x - mark m J x

theorem exp_kernel (m : ℕ) (J U : Finset Site) (x : Config) :
    exp (kernel m J U x) = (cube m).dens (J ∪ U) x / (cube m).dens J x := by
  rw [kernel,mark,mark,exp_sub,exp_log ((cube m).dens_pos ..),exp_log ((cube m).dens_pos ..)]

theorem predicts (m : ℕ) (J U : Finset Site) : Predicts J U (kernel m J U) := by
  refine ⟨((cube m).continuous_log _).sub ((cube m).continuous_log _),?_,fun x => ?_⟩
  · exact fun _ _ he => congrArg₂ (· - ·) (congrArg log ((cube m).dens_depends _ he))
      (congrArg log ((cube m).dens_depends J fun i hi => he i (mem_union_left _ hi)))
  have h : DependsOn (fun y => ((cube m).dens J y)⁻¹) (J : Set Site) :=
    fun _ _ he => congrArg Inv.inv ((cube m).dens_depends _ he)
  simp only [exp_kernel,div_eq_inv_mul,mean_mul h,(cube m).mean_dens
    (subset_union_left (s₁ := J) (s₂ := U)),inv_mul_cancel₀ ((cube m).dens_pos J x).ne']

theorem Predicts.compare (h : Predicts J U f) (hu : J ∪ U ⊆ box m) :
    Expense (sample m).toMeasure (fun x => f x - kernel m J U x) 1 := by
  let r := fun x => exp (f x - kernel m J U x)
  have hc := h.continuous.sub (predicts m J U).continuous
  have hr : Continuous r := continuous_exp.comp hc
  have hd : DependsOn r ((J ∪ U : Finset Site) : Set Site) := fun _ _ he =>
    congrArg exp (congrArg₂ (· - ·) (h.support he) ((predicts m J U).support he))
  refine Expense.of_exp hc (le_of_eq ?_)
  change (∫ x, r x ∂(sample m).toMeasure) = 1
  rw [cube_integral hu hr hd,(cube m).expect_mean hr hd]
  have he (x) : r x * (cube m).dens (J ∪ U) x = exp (f x) * (cube m).dens J x := by
    dsimp only [r]
    rw [exp_sub,exp_kernel,div_div_eq_mul_div,div_mul_cancel₀ _ ((cube m).dens_pos _ x).ne']
  simp_rw [he]
  rw [← integral_mean_mul (f := fun x => exp (f x)) (continuous_exp.comp h.continuous)
    ((cube m).continuous_dens J)
    ((cube m).dens_depends J)]
  simp only [h.one,one_mul,Weight.dens,integral_mean J (cube m).continuous,(cube m).one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall
end
