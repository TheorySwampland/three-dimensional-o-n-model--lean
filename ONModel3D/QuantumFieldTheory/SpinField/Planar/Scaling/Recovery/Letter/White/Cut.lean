module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.White.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cost.Retained

/-! # A common column deletion for every point of a subcell -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.White

open MeasureTheory Filter Finset StatisticalMechanics Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root
open Scaling.Equator.Window
open scoped ENNReal Classical

open Pulse Posterior
open Pulse.Cost (scale scale_mem select)
open Posterior.Precision (reveal reveal_zero)

variable {I : Type} (C : I → Finset Site) (A B : Finset I)

def close (S : Finset Site) (r : ℝ) (i : I) : Prop :=
  ∃ x ∈ C i, ∃ z ∈ S, ‖x-z‖ ≤ 2*r

def cut (S : Finset Site) (r : ℝ) (i : I) (k : Coordinate C A B) : Bool :=
  decide (close C S r i ∨ ∃ y ∈ C i, ‖y - position C A B k‖ ≤ r)

def mask (S : Finset Site) (r : ℝ) (k : Coordinate C A B) :=
  cut C A B S r (label C A B k)

def retained (S : Finset Site) (r : ℝ) (w : I → ℝ) (i : I) :=
  reveal (both C A B w) (select (cut C A B S r i)) 0

theorem retained_cont (S : Finset Site) (r : ℝ) (w : I → ℝ) (i : I)
    (u) : Continuous (retained C A B S r w i u) := by
  rw [retained, reveal_zero]
  split
  · exact continuous_const
  exact continuous_pointReading _ _ _

variable {C A B} {S : Finset Site} {r : ℝ} {i : I} {x : Site}

theorem cut_iff (k : Coordinate C A B) :
    cut C A B S r i k = true ↔ close C S r i ∨
      ∃ y ∈ C i, ‖y - position C A B k‖ ≤ r := by simp [cut]

theorem mask_near (hr : 0 ≤ r) (hs : ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, ‖x-y‖ ≤ r/128)
    (k l : Coordinate C A B) (h : mask C A B S r k l = true) :
    Cost.Near S r (position C A B k) (position C A B l) := by
  rcases (cut_iff l).mp h with ⟨x,hx,z,hz,hxz⟩ | ⟨x,hx,hxl⟩
  · refine .inl ⟨z,hz,(norm_sub_le_norm_sub_add_norm_sub _ x _).trans ?_⟩
    linarith only [hr,hs _ _ (position_mem C A B k) _ hx,hxz]
  refine .inr ((norm_sub_le_norm_sub_add_norm_sub _ x _).trans ?_)
  linarith only [hr,hs _ _ (position_mem C A B k) _ hx,hxl]


theorem far_pins (hr : 0 ≤ r) (hx : x ∈ C i) (hf : ¬ close C S r i) :
    Disjoint S (move x (box (scale r - 1))) := by
  refine disjoint_left.mpr fun y hy hu => hf ⟨x,hx,y,hy,?_⟩
  exact (scale_mem hr hu).trans (by linarith)

theorem retained_depends (hr : 0 ≤ r) (hx : x ∈ C i) (w : I → ℝ)
    (u : Coordinate C A B × Fin 2) :
    DependsOn (retained C A B S r w i u) (↑(move x (box (scale r - 1))) : Set Site)ᶜ := by
  rw [retained, reveal_zero]
  intro σ τ h
  split
  · rfl
  rename_i hn
  have he : position C A B u.1 ∉ move x (box (scale r - 1)) :=
    fun hu => hn ((cut_iff u.1).mpr (.inr ⟨x,hx,scale_mem hr hu⟩))
  rw [both, pointReading, pointReading, h _ he]

theorem retained_zero (A B : Finset I) (h : close C S r i) (w : I → ℝ) :
    retained C A B S r w i = 0 := by
  funext u
  rw [retained, reveal_zero, select, ite_eq_left ((cut_iff _).mpr (.inl h))]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.White
end
