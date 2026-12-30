module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Part
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Slot.Product
import Mathlib.Analysis.Analytic.Constructions

/-! One local update, split according to whether all selected
parts are principal. Summing over the choices of parts recovers
the direct multilinear expression with one argument per site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report

open Network Network.Flow
open Flow.Slot (Mass)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Packing (Grid)
open Finset
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Frame κ} {u Δ σ : ℝ} {m : ℕ}
local notation "X" => Table.Map F.Tone
local notation "W" => Mass F u
local notation "Y" => (A → W)

def principal {n : ℕ} (b : Fin n → Bool) := decide (∀ i, b i = true)

structure Step {κ : Type} (F : Frame κ) (u Δ σ : ℝ) (m : ℕ) (A Θ : Type)
    [Fintype A] [Fintype Θ] where
  η : Wide
  mark : Fin 2 → A → ℝ
  r : ℝ
  clearance : ℝ
  C : ℝ
  positive : 0 < C
  protect : 1 ≤ F.protect
  grading : Grading F m
  region : Region grading u u r clearance
  weights : Fourier m A Θ Δ C
  op : Replacement F u Δ σ

namespace Step

variable (S : Step F u Δ σ m A Θ)
local notation "Sites" => Active m S.r

def layout (s : Sites) (j : Fin s.val.card → Mode A) :=
  S.region.layout s.val (mem_powerset.mp s.property) (fun i => grow (j i))

def depth (s : Sites) (j : Fin s.val.card → Mode A) (i : Fin s.val.card) :=
  S.grading.select s.val (site s.val i) (grow (j i))

def term (x : X) (z : ℝ × Y) (c : A) (θ : Θ) (s : Sites) (j : Fin s.val.card → Mode A)
    (b : Fin s.val.card → Bool) : W :=
  S.weights.coefficient c θ s.val j •
    (S.layout s j).product S.η S.protect S.region.small
      (fun i => S.op.part S.mark (S.depth s j i) (j i) (b i) x z)

def portion (d : Bool) (x : X) (z : ℝ × Y) (c : A) (θ : Θ) (s : Sites)
    (j : Fin s.val.card → Mode A) (b : Fin s.val.card → Bool) : W :=
  if principal b = d then S.term x z c θ s j b else 0

def collect (d : Bool) (x : X) (z : ℝ × Y) : Y := fun c =>
  ∑ θ, ∑ s : Sites, ∑ j, ∑ b, S.portion d x z c θ s j b

def leading (x : X) (a : ℝ) := S.collect true x (a,0)

def scalar := S.op.scalar S.mark

def update (x : X) (U : Y) :=
  S.leading x (S.scalar x U) + S.collect false x (S.scalar x U,U)

variable (x : Table.Map F.Tone) (z : ℝ × (A → Mass F u)) (c : A) (θ : Θ) (s : Active m S.r)
    (j : Fin s.val.card → Mode A) (b : Fin s.val.card → Bool)

theorem split :
    S.portion true x (z.1,0) c θ s j b + S.portion false x z c θ s j b = S.term x z c θ s j b := by
  by_cases hb : principal b = true
  · have he : ∀ i, b i = true := of_decide_eq_true hb
    have hn : principal b ≠ false := by simp [hb]
    rw [portion,portion,ite_eq_left hb,ite_eq_right hn,add_zero]
    simp only [term,he]
    exact congrArg (fun v => S.weights.coefficient c θ s.val j •
      (S.layout s j).product S.η S.protect S.region.small v)
        (funext fun i => (S.op.part_true S.mark (S.depth s j i) (j i) x z).symm)
  simp [portion,Bool.eq_false_iff.mpr hb]

def combined (x : X) (U : Y) (n : ℕ) (j : Mode A) :=
  ∑ b, S.op.part S.mark n j b x (S.scalar x U,U)

theorem update_apply (U : Y) :
    S.update x U c = ∑ θ, ∑ s : Sites, ∑ j,
      S.weights.coefficient c θ s.val j •
        (S.layout s j).product S.η S.protect S.region.small
          (fun i => S.combined x U (S.depth s j i) (j i)) := by
  simp only [update,Pi.add_apply,leading,collect,← sum_add_distrib]
  refine sum_congr rfl fun θ _ => sum_congr rfl fun s _ => sum_congr rfl fun j _ => ?_
  rw [show (fun i => S.combined x U (S.depth s j i) (j i)) =
    (fun i => ∑ b, S.op.part S.mark (S.depth s j i) (j i) b x (S.scalar x U,U)) from rfl,
      ContinuousMultilinearMap.map_sum,Finset.smul_sum]
  exact sum_congr rfl fun b _ => S.split x (S.scalar x U,U) c θ s j b

theorem combined_letter (U : Y) (n : ℕ) (a : A) :
    S.combined x U n (.inr a) = U a := by
  rw [combined,Fintype.sum_bool]
  exact zero_add _

theorem combined_zero (U : Y) (j : Fin 2) :
    S.combined x U 0 (.inl j) = colors S.mark U j := by
  rw [combined,Fintype.sum_bool]
  exact S.op.raw S.mark j x U

theorem combined_color (U : Y) {n : ℕ} (hn : n ≠ 0) (j : Fin 2) :
    S.combined x U n (.inl j) = ((S.op.factor x)⁻¹)^n •
      (S.op.first x (colors S.mark U) • S.op.leg j x) +
        S.op.residual n x (colors S.mark U j) := by
  rw [combined,Fintype.sum_bool]
  exact S.op.compressed S.mark hn j x U

end Step
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report
end
