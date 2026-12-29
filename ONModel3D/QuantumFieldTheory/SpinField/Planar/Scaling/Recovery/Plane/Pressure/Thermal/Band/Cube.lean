module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Band.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Unfolding
import Mathlib.Tactic.FinCases

/-! Combine a temporal interval and a transverse band into an actual
cubic chart, keeping both oriented and unoriented seam information. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal

open StatisticalMechanics PhaseDiagram


open PhaseDiagram.Pressure (box_mem_iff)

theorem axis_cases (j : Fin 2) (a : Fin 3) :
    a = 0 ∨ a = j.succ ∨ a = (other j).succ := by
  fin_cases j <;> fin_cases a <;> decide

theorem transverse_ne (j : Fin 2) : (other j).succ ≠ j.succ :=
  fun h => other_ne j (Fin.succ_injective _ h)

theorem point_bound {x : Site} {n : ℕ} (hx : x ∈ box n) (a : Fin 3) : Within n (x a) :=
  (box_mem_iff x n).mp hx a

theorem move_same (x : Site) (a : Fin 3) : (x + Pi.single a 1 : Site) a = x a + 1 := by
  rw [Pi.add_apply,Pi.single_eq_same]

theorem move_other (x : Site) {a b : Fin 3} (h : b ≠ a) : (x + Pi.single a 1 : Site) b = x b := by
  rw [Pi.add_apply,Pi.single_eq_of_ne h,add_zero]

variable {I T : Type} {D : Shape I} {s : Gluing D} {t : T → T}

theorem dirs_spin (t : T → T) (s : Gluing D) (a : Fin 2) (p : T × Cell D) :
    dirs t (s.step 0) (s.step 1) a.succ p = (p.1,s.step a p.2) := by
  fin_cases a <;> rfl

namespace Band

variable {j : Fin 2} {n : ℕ} (b : Band s j n) (c : Time t n)

def point (x : Site) : T × Cell D :=
  (c.point (x 0), b.cell (x j.succ) (x (other j).succ))

def reversed (x : Site) (a : Fin 3) : Bool :=
  if a = (other j).succ then b.reverse (x j.succ) else false

theorem point_inj : Set.InjOn (b.point c) (↑(box n) : Set Site) := by
  intro x hx y hy he
  have hx₀ := point_bound hx 0
  have hy₀ := point_bound hy 0
  have h₀ : x 0 = y 0 := c.inj hx₀.1 hx₀.2 hy₀.1 hy₀.2 (congrArg Prod.fst he)
  obtain ⟨h₁,h₂⟩ := b.injective (point_bound hx j.succ) (point_bound hy j.succ)
    (point_bound hx (other j).succ) (point_bound hy (other j).succ) (congrArg Prod.snd he)
  funext a
  rcases axis_cases j a with rfl|rfl|rfl
  · exact h₀
  · exact h₁
  exact h₂

theorem reversed_along (x : Site) (a : Fin 3) :
    b.reversed x a = b.reversed (x + Pi.single a 1) a := by
  by_cases ha : a = (other j).succ
  · subst a
    simp only [reversed,move_other x (transverse_ne j).symm]
  simp only [reversed,ite_eq_right ha]

theorem point_step (x : Site) (a : Fin 3) (hx : x ∈ box n) (hy : x + Pi.single a 1 ∈ box n) :
    if b.reversed x a then dirs t (s.step 0) (s.step 1) a (b.point c (x + Pi.single a 1)) =
        b.point c x
    else dirs t (s.step 0) (s.step 1) a (b.point c x) = b.point c (x + Pi.single a 1) := by
  have hz : Within n (x a+1) := by
    rw [← move_same]
    exact point_bound hy a
  rcases axis_cases j a with rfl|rfl|rfl
  · have hr : b.reversed x 0 = false := by
      simp only [reversed,ite_eq_right (other j).succ_ne_zero.symm]
    have hc := c.step (x 0) (point_bound hx 0).1 hz.2
    simp only [hr,Bool.false_eq_true,ite_false,point,move_same,
      move_other x j.succ_ne_zero,move_other x (other j).succ_ne_zero]
    exact Prod.ext hc rfl
  · have hr : b.reversed x j.succ = false := by
      simp only [reversed,ite_eq_right (transverse_ne j).symm]
    simp only [hr,Bool.false_eq_true,ite_false,point,dirs_spin,move_same,
      move_other x j.succ_ne_zero.symm,move_other x (transverse_ne j)]
    exact Prod.ext rfl (b.normal_step (point_bound hx _) hz (point_bound hx _))
  simp only [reversed,ite_true,point,dirs_spin,move_same,
    move_other x (other j).succ_ne_zero.symm,move_other x (transverse_ne j).symm]
  have hs := b.tangent_step (x j.succ) (point_bound hx _) hz
  split_ifs at hs ⊢ <;> exact Prod.ext rfl hs

def unfolding : Unfolding (dirs t (s.step 0) (s.step 1)) n where
  point := b.point c
  reverse := b.reversed
  inj := b.point_inj c
  orient x a _ _ := b.reversed_along x a
  step := b.point_step c

theorem sealed [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]
    (hn : 0 < n) (ht : Function.Injective t) :
    (b.unfolding c).chart.Sealed Finset.univ :=
  (b.unfolding c).sealed hn
    (dirs_injective ht (s.step_injective 0) (s.step_injective 1)) _

theorem index_time (x : Site) :
    (b.unfolding c).index (x,0) = (b.point c x,0) := by
  simp [Unfolding.index,Unfolding.base,unfolding,reversed,(other j).succ_ne_zero.symm]

theorem index_normal (x : Site) :
    (b.unfolding c).index (x,j.succ) = (b.point c x,j.succ) := by
  simp [Unfolding.index,Unfolding.base,unfolding,reversed,(transverse_ne j).symm]

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal
end
