module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Physical.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Family

/-!
# Moving a distinguished spin next to the first insertion

The extraction of a pair uses the same permutation for both the
labels and the spatial arguments. Two labels with identical lattice
observables give the same separated reading.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Physical

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction Construction
open Construction.Response (mesh mesh_vanishing)
open Tier (Space basis)
open scoped Topology InnerProductSpace ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {ι E : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    {θ : ι → ι} {Δ B : ℝ} {k m : ℕ}

open Multipole.Jet (Section Good)
open Tower.Charge (Realization)
open Tower.Charge.Chart (value)
local notation "p₀" => basis 2
local notation "e₂" => (axis (d := 2) 2)

variable [AddCommGroup E] [Module ℝ E] {P : Tower.System ν z n E}
    {v w : Point 2} (F : Realization P Δ B)

open Construction.ContactGrid
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)

def order (i : Fin m) : Fin (2+m) ≃ Fin (m+2) :=
  (finCongr (Nat.add_comm 2 m)).trans (Equiv.swap 1 i.succ.succ)

theorem reorder {α : Type} (a b : α) (x : Fin m → α) (i : Fin m) :
    (Fin.cons a (Fin.cons b x) : Fin (m+2) → α) ∘ order i =
      Fin.append ![a,x i] (Function.update x i b) := by
  funext j
  cases j using Fin.addCases with
  | left j =>
    rw [Function.comp_apply,Fin.append_left]
    fin_cases j
    · change (Fin.cons a (Fin.cons b x) : Fin (m+2) → α) (Equiv.swap 1 i.succ.succ 0) = a
      rw [Equiv.swap_apply_of_ne_of_ne (by simp) (Fin.succ_ne_zero _).symm,Fin.cons_zero]
    change (Fin.cons a (Fin.cons b x) : Fin (m+2) → α) (Equiv.swap 1 i.succ.succ 1) = x i
    rw [Equiv.swap_apply_left,Fin.cons_succ,Fin.cons_succ]
  | right j =>
    have he : order i (Fin.natAdd 2 j) = Equiv.swap 1 i.succ.succ j.succ.succ := by
      apply congrArg (Equiv.swap 1 i.succ.succ)
      ext
      simp only [finCongr_apply,Fin.val_cast,Fin.val_natAdd,Fin.val_succ]
      omega
    rw [Function.comp_apply,he,Fin.append_right]
    by_cases h : j = i
    · subst j
      rw [Equiv.swap_apply_right,Function.update_self]
      rfl
    have h₁ : j.succ.succ ≠ 1 := (Fin.succ_injective _).ne (Fin.succ_ne_zero j)
    have h₂ : j.succ.succ ≠ i.succ.succ := by simpa using h
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂,Fin.cons_succ,
      Fin.cons_succ,Function.update_of_ne h]

theorem source_eq (hj : PointSource.Joint ν Y H) (hn : Tendsto n atTop atTop)
    {l r : Fin m → ι} {y : Config 2 m} (hy : Function.Injective y)
    (he : ∀ i, (Y (l i)).X = (Y (r i)).X) : H m l y = H m r y := by
  have hm := Compact.representatives (mesh_vanishing.comp hn) y
  refine tendsto_nhds_unique (hj.tendsto l hy hm) ((hj.tendsto r hy hm).congr fun j => ?_)
  rw [PointSource.reading,PointSource.reading,
    show (fun i => (Y (r i)).X j) = fun i => (Y (l i)).X j from
      funext fun i => congrFun (he i).symm j]

theorem spin_mirror (c : Fin 2) :
    (F.source (F.mirror (F.spin c))).X = (F.source (F.spin c)).X := by
  have he : axisReflection 2 0 0 = 0 := by
    funext i
    by_cases hi : i = 2 <;> simp [axisReflection,hi]
  funext j ξ
  rw [F.mirror_eq,F.spin_eq]
  simp only [Tower.flip,PointSource.spin,Function.comp_apply,he]

theorem double_mirror (a : F.Label) : (F.source (F.mirror (F.mirror a))).X = (F.source a).X := by
  funext j
  rw [F.mirror_eq,F.mirror_eq,Tower.Charge.flip_twice]

theorem point_mirror (y : P.carrier) :
    (F.source (F.mirror (F.point y))).X =
      (F.source (F.point (F.symmetry.act (Tower.Motion.coord 2) y))).X := by
  funext j ξ
  rw [F.mirror_eq,F.point_eq,F.point_eq,F.symmetry.value,Tower.Motion.act_apply,
    Tower.Motion.coord_index]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Physical
end
