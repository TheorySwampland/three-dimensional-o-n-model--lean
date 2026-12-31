module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.World
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Isolate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross.Match

/-! Match the annular report at the actual stopping layer to
one selected leg in the shared cylinder experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Finset Reference Meet
open Meet.Erase (inputs rows)
open UniqueCFT.Report (Law)
open Recovery.Layer.Band.Tree (power extent extra extract)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Magnetic.Word.Cross (Place Full)
open Meet.Reading (project)
open Selection.Return.Local.Digit.Hole (ancestor)
open Meet.Separation (Outside)
open WordJet (Direction)
open scoped Classical

variable {A : Type} [Fintype A] {m g D L N : ℕ} {K : Channel (width m) A}
    (hc : Mixing.Interior K) (w : List Signal.Mark)
    (u : Finset (Index w)) (i : Index w)
local notation "Y" => shell m g L
local notation "T" => stop m g L (Prod.fst (Prod.snd (w.get i)))
local notation "Z" => ancestor m (T+1) (Prod.fst (w.get i))
variable (P : Place D L N (extent m (stop m g L (w.get i).2.1)))
    (h : sites K (shell m g L) w ⊆ box (4*D))

set_option maxHeartbeats 1250000 in
include hc in
theorem annulus [Nonempty A] (hz : P.z = width (extent m T) • Z) (hL : L ≤ N)
    (x : Recovery.Letter.Word (Recovery.Letter.Word A (extent m T)) N)
    (z : Outside A (L/2) L) :
    (Ring.outside (power (Terminal.rule hc) T) (extra (L/2) (extract hL x))).mass z =
      (draw K Y w i (project h (P.portion x))).mass ((position Z L).symm z) := by
  let a : A := Classical.arbitrary A
  let y : Full A A (extent m T) L N := (fun _ => a,x)
  have he := world_row hc a T P Z hz hL y ((position Z L).symm z)
  rw [Equiv.apply_symm_apply] at he
  refine he.symm.trans ?_
  unfold draw
  refine congrArg (fun s => (rows K (ring Z L) T s).mass ((position Z L).symm z))
    (funext fun j => ?_)
  exact world_view a P y ⟨j.val,h (included K Y w i (by
    simp only [support,mem_insert]; exact .inr (.inr (.inr j.property))))⟩

open PowerSeries (coeff)
open Magnetic.Word.Cross (actual determinant)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    (d : Fin 2 → A → ℝ) {q : Letters A}

set_option maxHeartbeats 1250000 in
include hc in
theorem annular_test (hq : Homogeneous q) (hz : P.z = width (extent m T) • Z)
    (hL : L ≤ N) (hi : Isolated K Y w i P) (hd : ∀ c a, |d c a| ≤ 1)
    (b : Law A) (F : Exterior.sheet D A → Direction) (k : ℕ) :
    ∃ m₀ H : Full A A (extent m T) L N → ℝ, (∀ x, |m₀ x| ≤ 1) ∧
      (∀ x, |H x| ≤ 1) ∧ Cross.Inner (L/2) m₀ ∧ Cross.Outer L H ∧
      coeff k (determinant
        (actual (Ring.hide b (L/2) (power (Terminal.rule hc) T)) q.toMeasure hL)
        Prod.fst (F ∘ P.view) m₀ H) =
      ∑ o, |coeff k (divided K Y d w u i q
        (weighted (entries q (box (4*D))) (project h) F) o)| := by
  obtain ⟨f,hf,he⟩ := trial_sum K Y d w u i q h F k
  let e : Outside A (L/2) L ≃ Output Y w A i := (position Z L).symm
  let B := trial K Y d w u i f (project h)
  let r := marker K Y d w i ∘ project h
  refine ⟨r ∘ P.view,fun x => B (e (extra (L/2) x.1),P.view x),
    fun _ => hd _ _,fun _ => payoff_le K Y d w u i f hd hf _ _,hi.inner d h,
    hi.outer d u f h (e ∘ extra (L/2)),?_⟩
  rw [Cross.match_determinant P _ hq hL b (draw K Y w i ∘ project h)
    e (annulus hc w i P h hz hL) F r B]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
