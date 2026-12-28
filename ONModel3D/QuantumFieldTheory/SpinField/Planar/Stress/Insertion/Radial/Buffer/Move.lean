module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer.Step

/-! # Moving one inserted index through a concatenated word -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {m n : ℕ}

/-- The first index on the reflected side becomes the first index on
the inner side, leaving the order within each old word unchanged. -/
def move (m n : ℕ) : Fin ((m+1)+n) ≃ Fin (m+(n+1)) where
  toFun := Fin.addCases (Fin.cases (Fin.natAdd m 0) (Fin.castAdd (n+1)))
    (fun k => Fin.natAdd m k.succ)
  invFun := Fin.addCases (fun k => Fin.castAdd n k.succ)
    (Fin.cases (Fin.castAdd n 0) (Fin.natAdd (m+1)))
  left_inv k := by
    cases k using Fin.addCases with
    | left k => cases k using Fin.cases <;> simp
    | right k => simp
  right_inv k := by
    cases k using Fin.addCases with
    | left k => simp
    | right k => cases k using Fin.cases <;> simp

theorem move_cons {α : Type} (x : Fin m → α) (y : Fin n → α) (z : α) :
    Fin.append x (Fin.cons z y) ∘ move m n = Fin.append (Fin.cons z x) y := by
  funext k
  cases k using Fin.addCases with
  | left k => cases k using Fin.cases <;> simp [move]
  | right k => simp [move]

variable {z : Point 2} {Δ : ℝ} {G : ScalarStressKernel 2 (Fin 2)}

theorem shrink_inversion (hz : radius z = 1/2) : shrink • inversion z = z := by
  rw [inversion, hz, smul_smul, show shrink * ((1/2:ℝ)^2)⁻¹ = 1 by norm_num [shrink], one_smul]

theorem move_points (hz : radius z = 1/2) (i : Fin 2) (a b : Word) :
    Fin.append a.outer (step hz i b).point ∘ move a.length b.length =
      (fun k => shrink • (1 : Tensor).mulVec
        (Fin.append (step hz i a).outer b.point k) + 0) := by
  change Fin.append a.outer (Fin.cons z (shrink • b.point)) ∘ move a.length b.length = _
  rw [move_cons]
  funext k
  simp only [Matrix.one_mulVec, add_zero]
  cases k using Fin.addCases with
  | left k =>
    rw [Fin.append_left, Fin.append_left]
    cases k using Fin.cases with
    | zero => simp only [Word.outer, Function.comp_apply, step, Fin.cons_zero, shrink_inversion hz]
    | succ j =>
      simp only [Word.outer, Function.comp_apply, step, Fin.cons_succ, Pi.smul_apply,
        inv_scale shrink_pos, smul_inv_smul₀ shrink_pos.ne']
  | right k => simp [step]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer
end
