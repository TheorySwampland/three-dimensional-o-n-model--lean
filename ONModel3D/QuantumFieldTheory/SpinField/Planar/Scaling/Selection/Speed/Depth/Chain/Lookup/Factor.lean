module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Harmonic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Channel.Expansion
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Tactic.Ring

/-! A finite trigonometric terminal table yields a uniform expansion
on the actual lattice cells. The erased site does not enter the product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup

open Selection.Letter.Period.Magnetic (Trig Trigonometric)
open UniqueCFT.Report (Law)
open scoped Classical

variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A]

open Critical MeasureTheory Filter QFTInfra.Foundation
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Selection.Letter.Period.Magnetic (Expansion)

private theorem erased_sum {B : Type} (m : ℕ) (a : B) (j : B → ℝ)
    (v : Site → ℝ) (Δ : ℝ) (y : ↥((box m).erase 0) → B) :
    (∑ i : ↥(box m), Mask.weight (fun x => v x / (width m:ℝ)^3) i.val *
      (width m:ℝ)^Δ * j (Meet.Restart.Tagged.Omit.pad a y i)) =
      ∑ i, (width m:ℝ)^(Δ-3) * v i.val * j (y i) := by
  let e (i : ↥((box m).erase 0)) : ↥(box m) := ⟨i.val,Finset.mem_of_mem_erase i.property⟩
  have he : Function.Injective e := fun i k h => Subtype.ext (congrArg (fun j : ↥(box m) => j.val) h)
  symm
  refine Fintype.sum_of_injective e he _ _ ?_ fun i => ?_
  · intro i hi
    have hz : i.val = 0 := by
      by_contra hn
      exact hi ⟨⟨i.val,Finset.mem_erase.mpr ⟨hn,i.property⟩⟩,rfl⟩
    simp [Mask.weight, hz]
  · have hi := (Finset.mem_erase.mp i.property).1
    have hw : 0 < (width m : ℝ) := Nat.cast_pos.mpr (width_pos m)
    simp only [e, Mask.weight, ite_eq_right hi, Meet.Restart.Tagged.Omit.pad,
      dite_eq_right hi, Real.rpow_sub hw, Real.rpow_ofNat]
    ring

theorem expansion {ψ : RealTest} {f : I → RealTest} {g : J → RealTest}
    {D : (Tag.Slot I J → ℝ) → Law (A × Tag.Bits)} {u : ℝ}
    (hD : Trigonometric D)
    (hs : ∀ a x, u < ‖x‖ → Stair.bundle (Tag.menu ψ f) g a x = 0) :
    ∃ C > (0:ℝ), ∀ (m : ℕ) (Δ : ℝ),
      Expansion (channel ψ f g m ((width m:ℝ)^Δ) D) Tag.mark Δ C u := by
  let l := Stair.bundle (Tag.menu ψ f) g
  obtain ⟨W,hW,hb⟩ := Stair.bound l
  obtain ⟨C,hC,h⟩ := hD.expansion Tag.mark (fun j c => (Tag.abs_mark j c).le)
    (show 0 ≤ W from zero_le_one.trans hW)
  refine ⟨C,hC,fun m Δ => h _ _ _ (Stair.color J Prod.snd)
    (fun a i => l a (Stair.point m i.val)) ?_ ?_ ?_⟩
  · exact fun a i => hb a m i.val (Finset.mem_of_mem_erase i.property)
  · rintro a i ⟨k,hk⟩
    apply hs
    rw [Stair.norm_point,lt_div_iff₀ (Nat.cast_pos.mpr (width_pos m) : 0 < (width m:ℝ))]
    exact hk.trans_le (by simpa only [Int.norm_eq_abs] using norm_le_pi_norm i.val k)
  · intro y
    refine congrArg D ?_
    funext a
    exact erased_sum m (Classical.choice (D 0).nonempty) (Tag.mark (Stair.color J Prod.snd a))
      (fun x => l a (Stair.point m x)) Δ y

omit [Fintype J] in
theorem support {ν : ProbabilityMeasure (SpinConfiguration 2)} {ε d : ℝ} {q r : ℕ}
    [MeasurableSpace A] {f : Piece.Row q r → RealTest}
    {T : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain} {ψ : RealTest} {g : J → RealTest}
    (h : Tag.Fits ν ε f T e d) (hψ : ∀ x, 1/4 ≤ ‖x‖ → ψ x = 0)
    (hg : ∀ j x, 3/8 < ‖x‖ → g j x = 0) :
    ∃ u ∈ Set.Ioo (0:ℝ) (1/2), ∀ a x, u < ‖x‖ → Stair.bundle (Tag.menu ψ f) g a x = 0 := by
  have hs : IsClosed (⋃ j, tsupport ⇑(f j)) :=
    isClosed_iUnion_of_finite fun j => isClosed_tsupport _
  obtain ⟨u,hu,hs⟩ := exists_lt_subset_ball hs (Set.iUnion_subset h.strict)
  refine ⟨max (3/8) u,⟨lt_max_of_lt_left (by norm_num), max_lt (by norm_num) hu⟩,?_⟩
  intro a x hx
  rcases a with ⟨(_|j),c⟩ | ⟨j,c⟩
  · exact hψ x ((show (1:ℝ)/4 ≤ 3/8 by norm_num).trans ((le_max_left _ _).trans hx.le))
  · change f j x = 0
    by_contra he
    have hv := hs (Set.mem_iUnion.mpr ⟨j,subset_tsupport _ he⟩)
    rw [Metric.mem_ball,dist_zero_right] at hv
    exact (not_lt.mpr (le_max_right _ _)) (hx.trans hv)
  · exact hg j x ((le_max_left _ _).trans_lt hx)
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup
end
