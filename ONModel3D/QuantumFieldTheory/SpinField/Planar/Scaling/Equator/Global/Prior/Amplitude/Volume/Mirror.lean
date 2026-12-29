module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Cube
public import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.Ring

/-! # The two halves of the free cube

Bonds inside the zero-time plane are shared equally between the upper
and lower halves. The Boltzmann weight is the product of the weight of
the closed upper half and its reflection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Volume

open Filter MeasureTheory
open scoped Topology

open StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read)
open NonGaussian (betaChi)
open scoped InnerProductSpace

variable {n : ℕ} {x : Site} {e : Site × Fin 3} {σ τ : Config}

/-- Reverse the time coordinate. -/
def fold (x : Site) : Site := Function.update x 0 (-x 0)

@[simp] theorem fold_zero (x : Site) : fold x 0 = -x 0 := Function.update_self ..

theorem fold_of_ne (x : Site) {i : Fin 3} (h : i ≠ 0) : fold x i = x i := Function.update_of_ne h ..

@[simp] theorem fold_fold (x : Site) : fold (fold x) = x := by
  funext i
  by_cases h : i = 0
  · subst i
    simp
  rw [fold_of_ne _ h,fold_of_ne _ h]

theorem fold_box : fold x ∈ box n ↔ x ∈ box n := by
  simp only [box,Fintype.mem_piFinset,Finset.mem_Icc]
  refine forall_congr' fun i => ?_
  by_cases h : i = 0
  · subst i
    rw [fold_zero]
    omega
  rw [fold_of_ne _ h]

theorem fold_plane (h : x 0 = 0) : fold x = x := by
  rw [fold,h,neg_zero,← h,Function.update_eq_self]

def reflect (σ : Config) : Config := fun x => σ (fold x)

theorem continuous_reflect : Continuous reflect := continuous_pi fun x => continuous_apply (fold x)

theorem reflect_preserving : MeasurePreserving reflect haar haar := by
  refine ⟨continuous_reflect.measurable,?_⟩
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Site => sphereLaw 2)
    (fun x y h => by rw [← fold_fold x,h,fold_fold])

/-- Bonds with both ends in the cube. -/
def inner (n : ℕ) : Finset (Site × Fin 3) :=
  (incidentBonds (box n)).filter fun e => e.1 ∈ box n ∧ target e ∈ box n

theorem mem_inner : e ∈ inner n ↔ e.1 ∈ box n ∧ target e ∈ box n := by
  rw [inner,Finset.mem_filter,mem_incident]
  exact ⟨fun h => h.2,fun h => ⟨Or.inl h.1,h⟩⟩

def bond (σ : Config) (e : Site × Fin 3) : ℝ := ⟪(σ e.1).val,(σ (target e)).val⟫_ℝ

theorem weight_inner (n : ℕ) (σ : Config) : weight betaChi (box n) 0 (read (box n) σ) =
    Real.exp (betaChi * ∑ e ∈ inner n, bond σ e) := by
  rw [weight]
  refine congrArg (fun r => Real.exp (betaChi * r)) ?_
  rw [inner,Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h₁ : e.1 ∈ box n
  · by_cases h₂ : target e ∈ box n
    · rw [ite_eq_left ⟨h₁,h₂⟩]
      simp only [dite_eq_left h₁,dite_eq_left (show e.1 + Pi.single e.2 1 ∈ box n from h₂)]
      rfl
    rw [ite_eq_right (fun h => h₂ h.2)]
    simp only [dite_eq_right (show e.1 + Pi.single e.2 1 ∉ box n from h₂),Pi.zero_apply,
      inner_zero_right]
  rw [ite_eq_right (fun h => h₁ h.1)]
  simp only [dite_eq_right h₁,Pi.zero_apply,inner_zero_left]

/-- Weight of a bond in the upper half. -/
def share (e : Site × Fin 3) : ℝ :=
  if 0 ≤ e.1 0 ∧ 0 ≤ target e 0 then if e.1 0 = 0 ∧ target e 0 = 0 then 1/2 else 1 else 0

/-- The reflected bond, again written in the positive direction. -/
def foldBond (e : Site × Fin 3) : Site × Fin 3 :=
  if e.2 = 0 then (fold (target e),0) else (fold e.1,e.2)

theorem fold_target (h : e.2 = 0) : fold (target e) + Pi.single 0 1 = fold e.1 := by
  funext i
  by_cases hi : i = 0
  · subst i
    simp only [Pi.add_apply,fold_zero,target,h,Pi.single_eq_same]
    ring
  simp only [Pi.add_apply,fold_of_ne _ hi,target,h,Pi.single_eq_of_ne hi,add_zero]

theorem fold_side (h : e.2 ≠ 0) : fold e.1 + Pi.single e.2 1 = fold (target e) := by
  funext i
  by_cases hi : i = 0
  · subst i
    simp only [Pi.add_apply,fold_zero,target,Pi.single_eq_of_ne h.symm,add_zero]
  simp only [Pi.add_apply,fold_of_ne _ hi,target]

theorem foldBond_ends (e : Site × Fin 3) :
    ((foldBond e).1 = fold (target e) ∧ target (foldBond e) = fold e.1) ∨
      ((foldBond e).1 = fold e.1 ∧ target (foldBond e) = fold (target e)) := by
  by_cases h : e.2 = 0
  · rw [foldBond,ite_eq_left h]
    exact Or.inl ⟨rfl,fold_target h⟩
  rw [foldBond,ite_eq_right h]
  exact Or.inr ⟨rfl,fold_side h⟩

theorem foldBond_foldBond (e : Site × Fin 3) : foldBond (foldBond e) = e := by
  by_cases h : e.2 = 0
  · have h' : foldBond e = (fold (target e),0) := ite_eq_left h
    rw [h',foldBond,ite_eq_left rfl]
    refine Prod.ext ?_ h.symm
    change fold (fold (target e) + Pi.single 0 1) = e.1
    rw [fold_target h,fold_fold]
  have h' : foldBond e = (fold e.1,e.2) := ite_eq_right h
  rw [h',foldBond,ite_eq_right h]
  exact Prod.ext (fold_fold _) rfl

theorem foldBond_mem (h : e ∈ inner n) : foldBond e ∈ inner n := by
  obtain ⟨h₁,h₂⟩ := mem_inner.mp h
  rw [mem_inner]
  rcases foldBond_ends e with h|h <;> rw [h.1,h.2,fold_box,fold_box]
  · exact ⟨h₂,h₁⟩
  exact ⟨h₁,h₂⟩

theorem bond_fold (σ : Config) (e : Site × Fin 3) : bond σ (foldBond e) = bond (reflect σ) e := by
  rcases foldBond_ends e with h|h <;> rw [bond,bond,h.1,h.2]
  · exact real_inner_comm _ _
  rfl

theorem share_add (e : Site × Fin 3) : share e + share (foldBond e) = 1 := by
  have ht : target e 0 = e.1 0 ∨ target e 0 = e.1 0 + 1 := by
    by_cases h : e.2 = 0
    · right
      rw [target,h,Pi.add_apply,Pi.single_eq_same]
    left
    rw [target,Pi.add_apply,Pi.single_eq_of_ne (Ne.symm h),add_zero]
  unfold share
  rcases foldBond_ends e with h|h <;> rw [h.1,h.2,fold_zero,fold_zero] <;>
    split_ifs <;> first | (exfalso; omega) | norm_num

/-- Weight of the closed upper half, with half of every bond in the plane. -/
def upper (n : ℕ) (σ : Config) : ℝ :=
  Real.exp (betaChi * ∑ e ∈ inner n, share e * bond σ e)

theorem weight_upper (n : ℕ) (σ : Config) :
    weight betaChi (box n) 0 (read (box n) σ) = upper n σ * upper n (reflect σ) := by
  rw [weight_inner,upper,upper,← Real.exp_add,← mul_add]
  refine congrArg (fun r => Real.exp (betaChi * r)) ?_
  have h : ∑ e ∈ inner n, share e * bond (reflect σ) e =
      ∑ e ∈ inner n, share (foldBond e) * bond σ e := by
    refine Finset.sum_nbij' foldBond foldBond (fun e => foldBond_mem) (fun e => foldBond_mem)
      (fun e _ => foldBond_foldBond e) (fun e _ => foldBond_foldBond e) fun e _ => ?_
    rw [foldBond_foldBond,bond_fold]
  rw [h,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← add_mul,share_add,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Volume
end
