module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Reach
import Mathlib.Tactic.Linarith

/-! Two distinct regions hit at one point only along an actual nesting.
The parent has a mark and a strictly larger final scale. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1800000
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture

open Spherical
open Spherical.Atlas (chart_continuous chart_norm)
open UniqueCFT.Rigidity.Profile (Vector)
open MeasureTheory Filter
open scoped Topology Classical

open Network Network.Flow
open Spherical.Mixed (Graph)
open Spherical.Pressure.Convolution (entry inventory reorder_of_inventory)

open Atlas (Cell)
open Spherical.Projection.Registration (Model)
open Finset

variable {κ : Type} {F : Frame κ} {M : Model F}
    {v : Graph} {a b : Fin v.word.1} {x : Atlas.Space}
    {d : Item × Atlas.Space → Set Atlas.Space} {D B : ℝ}


theorem enclosed_outer (hD : 1 ≤ D) (hB : 1 ≤ B) (h : v.Enclosed D B a b) :
    (v.word.2 b).marks ≠ 0 ∧ v.finalScale B a < v.finalScale B b := by
  have h₀ := Graph.final_pos (g := v) hB a
  have h₁ := le_mul_of_one_le_left h₀.le hD
  have hh : v.finalScale B a < v.holeScale D b :=
    (h₁.trans (le_add_of_nonneg_left dist_nonneg)).trans_lt h
  refine ⟨?_,hh.trans_le (Graph.hole_le hD hB b)⟩
  intro he
  have hz (e : Item) (he : e.marks = 0) : e.hole D = 0 := by
    cases e with
    | inl => rfl
    | inr => exact (Nat.succ_ne_zero _ he).elim
  rw [Graph.holeScale,hz _ he,mul_zero] at hh
  exact (not_lt.mpr h₀.le) hh

theorem Sheltered.nested (hd : Sheltered D B d v) (hp : v.Protected D B)
    (ha : x ∈ d (entry v a)) (hb : x ∈ d (entry v b)) (hne : a ≠ b) :
    v.Enclosed D B a b ∨ v.Enclosed D B b a := by
  rcases hp hne with h|h
  · have ht := dist_triangle (v.point a) x (v.point b)
    rw [dist_comm (v.point a) x] at ht
    have h₁ := hd.bound (x := x) (a := a) ha
    have h₂ := hd.bound (x := x) (a := b) hb
    unfold Graph.Separate at h
    linarith only [h,h₁,h₂,ht]
  exact h

theorem Sheltered.unique_plain (hd : Sheltered D B d v) (hp : v.Protected D B)
    (hD : 1 ≤ D) (hB : 1 ≤ B)
    (ha : x ∈ d (entry v a)) (hb : x ∈ d (entry v b))
    (hm : (v.word.2 a).marks = 0) (hn : (v.word.2 b).marks = 0) : a = b := by
  by_contra he
  rcases hd.nested hp ha hb he with h|h
  · exact (enclosed_outer hD hB h).1 hn
  exact (enclosed_outer hD hB h).1 hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
