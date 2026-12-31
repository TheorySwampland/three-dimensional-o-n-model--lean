module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Recursion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Axis
import Mathlib.Tactic.Abel

/-! Projecting the finite solutions to their prescribed degree
preserves the exact adjoint equation and the pin at the center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet

open Finset Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band
open Meet.Reading (Hilbert positive)
open Chain.Scale.Report.Gain.Interior (pairing)
open Word.Arm (Sampling)
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {s m n N : ℕ} {q : ℕ → Letters A}
    {K : Channel (width m) A} {κ : ℝ} {hc : Meet.Mixing.Interior K}
    {hκ : 0 < κ} {hq : ∀ i, Lower (q i) κ}
    {u : ∀ n, Sampling X (n+1)} {w : Solve q s X} {Y : X → Field q} {F : X → Law A s}

namespace Built

theorem forward (h : Built hc hκ hq u w Y F) (n j : ℕ) :
    Graded (n+1) (fun x => Y x n j) := by
  rw [show (fun x => Y x n j) =
    assemble (u n) (fun i => (applyAt hc hκ hq u w Y F n i).1 j) from funext fun x => (h n x j).1]
  exact assembled _ _

theorem backward (h : Built hc hκ hq u w Y F) (n j : ℕ) :
    Graded (n+1) (fun x => F x n j) := by
  rw [show (fun x => F x n j) =
    assemble (u n) (fun i => (applyAt hc hκ hq u w Y F n i).2 j) from funext fun x => (h n x j).2]
  exact assembled _ _

theorem grade (h : Built hc hκ hq u w Y F) (n j : ℕ) :
    Graded (n+1) (fun x => source hc hκ hq (Y x) (F x) n j) :=
  source_grade u hc hκ hq j fun i _ =>
    point_grade hκ hq j i (h.forward i j) (h.backward i (j+1))

theorem measured (h : Built hc hκ hq u w Y F) (D : Detector A X)
    (hN : D.sites ⊆ box N) (hs : N ≤ s) (n j : ℕ)
    (hv : ∀ i, Reverse.center D hN hs ((applyAt hc hκ hq u w Y F n i).2 j) =
      if n = 0 then (u n).point i else 0) (x : X) :
    Reverse.center D hN hs (F x n j) = if n = 0 then x else 0 := by
  rw [(h n x j).2,assemble_map]
  simp only [Function.comp_def,hv]
  by_cases he : n = 0
  · subst n
    exact identity (u 0) x
  simp only [he,ite_false,assemble,smul_zero,sum_const_zero]

def action (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ)
    (j : ℕ) (f : Reverse.Test A s) : Hilbert (q j) →ₗ[ℝ] ℝ where
  toFun v := pairing hc (positive (hq j) hκ) s f
    (Sensor.aggregate (Tree.combine s m) (canonical (positive (hq j) hκ) v))
  map_add' x y := by rw [map_add,map_add,pairing,map_add,_root_.add_apply]; rfl
  map_smul' c x := by rw [map_smul,map_smul,pairing,map_smul,_root_.smul_apply]; rfl

theorem step (h : Built hc hκ hq u w Y F) (n j : ℕ)
    (hv : ∀ i f, (applyAt hc hκ hq u w Y F n i).2 j f =
      Reverse.feedback hc hκ hq s (applyAt hc hκ hq u w Y F n i).1 j f +
      (source hc hκ hq (Y ((u n).point i)) (F ((u n).point i)) n j).2 f +
      (applyAt hc hκ hq u w Y F n i).2 (j+1) (Reverse.predict hc hκ hq s j f))
    (x : X) : Interior.defect hc hκ hq (F x n) (layers hκ hq (Y x) n) j =
      (source hc hκ hq (Y x) (F x) n j).2 := by
  apply LinearMap.ext
  intro f
  rw [Interior.defect,LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.comp_apply]
  change _ - action hc hκ hq j f (Y x n j) = _
  have he : assemble (u n) (fun i =>
      source hc hκ hq (Y ((u n).point i)) (F ((u n).point i)) n j) x =
      source hc hκ hq (Y x) (F x) n j := h.grade n j (u n) x
  rw [(h n x j).2,(h n x (j+1)).2,(h n x j).1,← he]
  simp only [assemble,map_sum,map_smul,Prod.snd_sum,Prod.smul_snd,LinearMap.sum_apply,
    LinearMap.smul_apply,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [hv,smul_add,smul_add]

  rw [add_sub_cancel_right]
  exact add_sub_cancel_left _ _

end Built

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet
end
