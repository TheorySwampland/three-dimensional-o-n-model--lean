module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Price.Reflection.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Match

/-!
# A matching on two slots per argument
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price.Reflection

open Critical NonGaussian MeasureTheory Filter
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open scoped Topology

open StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle
  (edgeProd matchings mem_matchings pairSum_eq_matchings)
open NonGaussian.Pairing
open Finset


variable {ι P : Type} (e : ι ≃ P × Fin 2)

def arg (i : ι) := (e i).1

def mate (i : ι) := e.symm (arg e i, if (e i).2 = 0 then 1 else 0)

theorem arg_mate (i : ι) : arg e (mate e i) = arg e i := by
  simp [arg, mate]

theorem mate_ne (i : ι) : mate e i ≠ i := by
  intro h
  have h' := congrArg (fun j => (e j).2) h
  simp only [mate, Equiv.apply_symm_apply] at h'
  split at h' <;> omega

theorem fiber (i j : ι) : arg e j = arg e i ↔ j = i ∨ j = mate e i := by
  refine ⟨fun h => ?_, by rintro (rfl|rfl) <;> simp [arg_mate]⟩
  by_cases he : (e j).2 = (e i).2
  · exact .inl (e.injective (Prod.ext h he))
  · right
    apply e.injective
    rw [mate, Equiv.apply_symm_apply]
    refine Prod.ext h ?_
    dsimp only
    split <;> omega

variable [Fintype ι] [LinearOrder ι] [Fintype P] [DecidableEq P]
variable (σ : Equiv.Perm ι)

def starts := univ.filter fun i => i < σ i

def feet (k : ↥(starts σ)) : Finset P := {arg e k.val, arg e (σ k.val)}

variable {σ} (hσ : σ ∈ matchings univ)

def start (hσ : σ ∈ matchings univ) (i : ι) : ↥(starts σ) :=
  ⟨min i (σ i), mem_filter.mpr ⟨mem_univ _, by
    rcases lt_or_gt_of_ne (((mem_matchings.mp hσ).2 i).mpr (mem_univ _)) with h|h
    · rw [min_eq_right h.le, (mem_matchings.mp hσ).1 i]
      exact h
    · rw [min_eq_left h.le]
      exact h⟩⟩

theorem start_eq (i : ι) (k : ↥(starts σ)) :
    start hσ i = k ↔ i = k.val ∨ i = σ k.val := by
  have hk := (mem_filter.mp k.property).2
  have hi := (mem_matchings.mp hσ).1
  rw [Subtype.ext_iff]
  change min i (σ i) = k.val ↔ _
  constructor
  · intro h
    rcases le_total i (σ i) with hle|hle
    · exact .inl ((min_eq_left hle).symm.trans h)
    · have h' := (min_eq_right hle).symm.trans h
      exact .inr ((hi i).symm.trans (congrArg σ h'))
  · rintro (h|h) <;> subst i
    · exact min_eq_left hk.le
    · rw [hi, min_eq_right hk.le]

theorem start_pair (i j : ι) :
    start hσ i = start hσ j ↔ i = j ∨ i = σ j := by
  rw [start_eq]
  change (i = min j (σ j) ∨ i = σ (min j (σ j))) ↔ _
  rcases le_total j (σ j) with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h, (mem_matchings.mp hσ).1, or_comm]

omit [Fintype P] in
theorem at_start (p : P) (k : ↥(starts σ)) :
    p ∈ feet e σ k ↔ k = start hσ (e.symm (p,0)) ∨ k = start hσ (e.symm (p,1)) := by
  have he (i : ι) : p = arg e i ↔ e.symm (p,0) = i ∨ e.symm (p,1) = i := by
    simp only [Equiv.symm_apply_eq, Prod.ext_iff, arg]
    rcases (show (e i).2 = 0 ∨ (e i).2 = 1 by omega) with h|h <;> simp [h]
  simp only [feet, mem_insert, mem_singleton, he, eq_comm (a := k), start_eq]
  tauto

def loops (hσ : σ ∈ matchings univ) :=
  univ.filter fun p => start hσ (e.symm (p,0)) = start hσ (e.symm (p,1))

theorem one (p : P) (hp : p ∈ loops e hσ) :
    ∃ k, ∀ j, p ∈ feet e σ j ↔ j = k := by
  refine ⟨start hσ (e.symm (p,1)), fun j => ?_⟩
  rw [at_start e hσ, (mem_filter.mp hp).2, or_self]

theorem two (p : P) (hp : p ∈ univ \ loops e hσ) :
    ∃ k l, k ≠ l ∧ ∀ j, p ∈ feet e σ j ↔ j = k ∨ j = l := by
  exact ⟨_, _, fun h => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨mem_univ _,h⟩),
    at_start e hσ p⟩

omit [DecidableEq P] in
theorem loop_iff (i : ι) : arg e i ∈ loops e hσ ↔ arg e i = arg e (σ i) := by
  let p := arg e i
  let j := e.symm (p,0)
  let k := e.symm (p,1)
  have hj : arg e j = p := by simp [arg, j]
  have hk : arg e k = p := by simp [arg, k]
  have hne : j ≠ k := by simp [j, k]
  have hm : k = mate e j := ((fiber e j k).mp (hk.trans hj.symm)).resolve_left hne.symm
  have ht : i = j ∨ i = k := by
    rw [hm, ← fiber]
    exact hj.symm
  have hn (a : ι) := ((mem_matchings.mp hσ).2 a).mpr (mem_univ _)
  rw [loops, mem_filter, and_iff_right (mem_univ _), start_pair]
  change (j = k ∨ j = σ k) ↔ _
  rw [or_iff_right hne, eq_comm (a := arg e i), fiber, or_iff_right (hn i)]
  rcases ht with h|h
  · rw [h, ← hm]
    exact ⟨fun a => by rw [a, (mem_matchings.mp hσ).1],
      fun a => by rw [← a, (mem_matchings.mp hσ).1]⟩
  · have hn' : j = mate e k := ((fiber e k j).mp (hj.trans hk.symm)).resolve_left hne
    rw [h, ← hn', eq_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price.Reflection
end
