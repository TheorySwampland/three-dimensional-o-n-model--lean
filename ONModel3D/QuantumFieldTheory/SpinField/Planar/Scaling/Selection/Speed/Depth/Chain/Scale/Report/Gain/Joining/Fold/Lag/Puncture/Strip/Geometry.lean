module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Strip.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Production.Demand
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Original.Support
import Mathlib.Tactic.Linarith

/-! The inserted box fits on at least one side of the two candidate strips. Both strips retain the same outer observation and contain the marked site on their inner side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Strip

open Critical Finset Reference TreeJet
open Recovery.Layer.Band.Tree (combine extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos center mem_move_box)
open Selection.Return.Local.Digit.Hole (ancestor)
open Survey (thickness district hub blocks stop)
open scoped Classical

variable {H m g j : ℕ} {p : Signal.Mark} {c : Site}

theorem separated (hj : 4 ≤ j) :
    let H := thickness 4 j
    (inset H).outer + 2*j^2 ≤ (outset H).inner := by
  have h₂ : 16 ≤ j^2 := Nat.pow_le_pow_left hj 2
  have h₄ : 16*j^2 ≤ j^4 := by
    rw [show 4 = 2+2 from rfl,pow_add]
    exact Nat.mul_le_mul_right _ h₂
  rw [thickness,max_eq_right (by omega)]
  exact (Nat.add_le_add_left (show 2*j^2 ≤ j^4/8 by omega) _).trans (overlap (by omega))

theorem position (m g H : ℕ) (p : Signal.Mark) (L : Strip H) :
    p.1 ∈ district m g H p L.inner := by
  refine Survey.district_mem.mpr (Critical.Cut.box_subset ?_ (Survey.hub_close p))
  exact Nat.le_add_left ..

theorem either (m g : ℕ) (p : Signal.Mark) (c : Site) (hj : 4 ≤ j) :
    let H := thickness 4 j
    Disjoint (StatisticalMechanics.move c (box (j^2))) (district m g H p (inset H).outer) ∨
      StatisticalMechanics.move c (box (j^2)) ⊆ district m g H p (outset H).inner := by
  intro H
  by_cases h : Disjoint (StatisticalMechanics.move c (box (j^2))) (district m g H p (inset H).outer)
  · exact Or.inl h
  obtain ⟨z,hz,hi⟩ := not_disjoint_iff.mp h
  refine Or.inr fun y hy => ?_
  have h₁ : (inset H).outer + 2*j^2 ≤ (outset H).inner := separated hj
  have ht := Nat.mul_le_mul_right (width (blocks m g H p)) h₁
  rw [add_mul] at ht
  have h₂ : 2*j^2 ≤ 2*j^2*width (blocks m g H p) := Nat.le_mul_of_pos_right _ (width_pos _)
  have h₃ : j^2 + j^2 + combine (inset H).outer (blocks m g H p) ≤
      combine (outset H).inner (blocks m g H p) := by
    unfold combine
    omega
  refine (mem_move_box ..).mpr ((norm_sub_le_norm_sub_add_norm_sub _ z _).trans
    ((add_le_add ((norm_sub_le_norm_sub_add_norm_sub _ c _).trans
      (add_le_add ((mem_move_box ..).mp hy)
        ((norm_sub_rev ..).trans_le ((mem_move_box ..).mp hz)))) ((mem_move_box ..).mp hi)).trans ?_))
  exact_mod_cast h₃

variable {A I J : Type} [Fintype I] [Fintype J] {S : Finset Site}
    {P : Kernel (↥S → A) I} {V : Kernel (↥S → A) J}

theorem sides (L : Strip H)
    (hp : P.Uses ↑(district m g H p L.inner))
    (hv : V.Uses (district m g H p L.outer : Set Site)ᶜ) :
    L.Sides m (stop m g H p.2.1) (ancestor m (stop m g H p.2.1+1) p.1) P.prob V.prob := by
  refine ⟨P.privateLaw,V.privateLaw,?_,?_⟩
  · intro y z hy
    refine hp y z fun i hi => hy i ?_
    rw [center,zero_add]
    exact Survey.district_mem.mp hi
  intro y z hy
  refine hv y z fun i hi => hy i ?_
  rw [center,zero_add]
  exact fun he => hi (Survey.district_mem.mpr he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Strip
end
