module

public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Route
public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Action
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic

/-! Nearest-neighbor steps in the covering lattice and on any periodic
quotient. The boundary of the inner cube contains every first exit,
even when the quotient identifies several neighbors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Geometry

open PhaseDiagram.Pressure (step_mem_box_succ)

def Adj (u v : Site) : Prop :=
  ∃ j : Fin 3, v = u + Pi.single j 1 ∨ u = v + Pi.single j 1

def shell (n : ℕ) := box n \ box (n-1)

variable {u v : Site} {n : ℕ}

theorem Adj.symm (e : Adj u v) : Adj v u := by
  obtain ⟨j,h⟩ := e
  exact ⟨j,h.symm⟩

theorem Adj.add (e : Adj u v) (w : Site) : Adj (w+u) (w+v) := by
  obtain ⟨j,h|h⟩ := e
  · exact ⟨j,.inl (by rw [h,add_assoc])⟩
  · exact ⟨j,.inr (by rw [h,add_assoc])⟩

theorem Adj.mem (e : Adj u v) (hu : u ∈ box n) : v ∈ box (n+1) := by
  obtain ⟨j,h|h⟩ := e
  · exact h ▸ (step_mem_box_succ hu j).1
  simpa only [h,add_sub_cancel_right] using (step_mem_box_succ hu j).2

variable {I : Type} [AddCommGroup I] [DecidableEq I] {β : ℝ}

theorem forward (hβ : 0 < β) (p : Site →+ I) (i : I) (d : Fin 3) :
    β ≤ Sign.interaction β p i (i + p (Pi.single d 1)) := by
  unfold Sign.interaction
  refine le_trans ?_ (Finset.single_le_sum (f := _) ?_ (Finset.mem_univ d))
  · rw [ite_eq_left rfl]
    exact le_add_of_nonneg_right (by split <;> first | exact hβ.le | exact le_rfl)
  · intro j _
    refine add_nonneg ?_ ?_ <;> split <;> first | exact hβ.le | exact le_rfl

theorem Adj.map (e : Adj u v) (hβ : 0 < β) (p : Site →+ I) (i : I) :
    β ≤ Sign.interaction β p (i + p u) (i + p v) := by
  obtain ⟨j,h|h⟩ := e
  · rw [h,map_add,← add_assoc]
    exact forward hβ p _ _
  · rw [Sign.interaction_symm,h,map_add,← add_assoc]
    exact forward hβ p _ _

theorem lift (p : Site →+ I) (i : I) {j : I} (h : 0 < Sign.interaction β p (i + p u) j) :
    ∃ v, Adj u v ∧ i + p v = j := by
  by_contra! hn
  apply h.not_ge
  refine Finset.sum_nonpos fun d _ => ?_
  have h₁ : i + p u + p (Pi.single d 1) ≠ j := by
    rw [add_assoc,← map_add]
    exact hn _ ⟨d,.inl rfl⟩
  have h₂ : j + p (Pi.single d 1) ≠ i + p u := by
    intro he
    apply hn (u - Pi.single d 1) ⟨d,.inr (sub_add_cancel ..).symm⟩
    rw [map_sub,← add_sub_assoc,← he,add_sub_cancel_right]
  rw [ite_eq_right h₁,ite_eq_right h₂,add_zero]

theorem exit (p : Site →+ I) (i : I) (hn : 0 < n) :
    ∀ j ∈ (box (n-1)).image (fun v => i + p v), ∀ k, 0 < Sign.interaction β p j k →
      k ∈ (box (n-1)).image (fun v => i + p v) ∨ k ∈ (shell n).image (fun v => i + p v) := by
  intro j hj k hk
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hj
  obtain ⟨y,hy,rfl⟩ := lift p i hk
  by_cases h : y ∈ box (n-1)
  · exact .inl (Finset.mem_image_of_mem _ h)
  have he := hy.mem hx
  rw [Nat.sub_add_cancel hn] at he
  exact .inr (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨he,h⟩))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Geometry
end
