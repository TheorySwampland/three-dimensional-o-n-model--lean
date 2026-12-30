module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Step

/-! Mass conservation holds on the full space of local measures.
The empty active set contributes the empty graph with coefficient
one, regardless of the input measure. -/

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

def vacuum (F : Frame κ) (u : ℝ) (η : Wide) : Mass F u :=
  Flow.Slot.point η ⟨Placement.empty,Placement.valid_empty F u⟩

theorem null_product (L : Placement.Layout F u u 0) (η : Wide)
    (hA : 1 ≤ F.protect) (hu : u < 1/2) (x : Fin 0 → W) :
    L.product η hA hu x = vacuum F u η := by
  let v : Fin 0 → Flow.Slot.Local F u := Fin.elim0
  have he : x = fun i => Flow.Slot.point η (v i) := funext fun i => Fin.elim0 i
  rw [he,L.product_point]
  rfl

namespace Step

variable (S : Step F u Δ σ m A Θ)
local notation "Sites" => Active m S.r

private theorem total (x : X) (U : Y) (θ : Θ) :
    (∑ c, ∑ s : Sites, ∑ j,
      S.weights.coefficient c θ s.val j •
        (S.layout s j).product S.η S.protect S.region.small
          (fun i => S.combined x U (S.depth s j i) (j i))) =
    (if θ = S.weights.base then 1 else (0:ℝ)) • vacuum F u S.η := by
  let e : Sites := ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  rw [sum_comm,sum_eq_single_of_mem e (mem_univ _)]
  · rw [sum_comm]
    have : IsEmpty (Fin e.val.card) := inferInstanceAs (IsEmpty (Fin 0))
    rw [Fintype.sum_unique,← sum_smul,S.weights.coefficient_total,ite_eq_left (show e.val = ∅ by rfl)]
    exact congrArg ((if θ = S.weights.base then 1 else (0:ℝ)) • ·)
      (null_product _ _ _ _ _)
  intro s _ hs
  have hn : s.val ≠ ∅ := fun h => hs (Subtype.ext h)
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  rw [← sum_smul,S.weights.coefficient_total,ite_eq_right hn,zero_smul]

theorem update_total (x : X) (U : Y) : ∑ c, S.update x U c = vacuum F u S.η := by
  simp only [S.update_apply]
  rw [sum_comm]
  simp_rw [S.total x U]
  simp

end Step
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report
end
