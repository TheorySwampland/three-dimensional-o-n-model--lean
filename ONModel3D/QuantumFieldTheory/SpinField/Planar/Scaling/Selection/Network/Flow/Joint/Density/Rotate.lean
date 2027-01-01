module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Row

/-! Average the measured rows over signed colors in the exact orthonormal basis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Critical
open Eliminate (Label low averaged turnList bandTurn turnList_averaged)
open Recovery.Letter.Restart.Symmetry (Signed)
open Letter.Packet.Field.Annulus.Symmetry (factor)
open Finsupp (linearCombination)
open Mark (Book)
open scoped RealInnerProductSpace Classical Matrix

namespace Color

variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
    {Q : FieldLaw 2} {Δ P : ℝ} (s : Spectrum Q Δ)
    (e : OrthonormalBasis κ ℝ (low Q Δ P))

def turn (g : Signed (Fin 2)) : Matrix κ κ ℝ :=
  Matrix.of fun i j => ⟪e j,bandTurn s.system s.orthogonal (1,g) (e i)⟫

theorem orthogonal : Orthogonal (turn s e) := by
  intro g
  let U := bandTurn s.system s.orthogonal (p := P) (1,g)
  have hu (i j) : ⟪U (e i),U (e j)⟫ = ⟪e i,e j⟫ :=
    (Letter.Packet.Field.Annulus.Symmetry.action s.system s.orthogonal (1,g)).inner_map_map
      (e i).val (e j).val
  have he : turn s e g * (turn s e g)ᵀ = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply,← orthonormal_iff_ite.mp e.orthonormal,
      ← hu,← e.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [real_inner_comm (e k) (U (e i))]
    rfl
  have hh := mul_eq_one_comm.mp he
  intro i j
  rw [← Matrix.one_apply (α := ℝ),← hh,Matrix.mul_apply]
  rfl

variable {a b : ℝ} (c : κ → Label a b →₀ ℝ) (f : Fin 2 → Label a b → J)

theorem combine (g : Signed (Fin 2)) (i : Fin 2)
    (hf : ∀ x : Label a b, factor g x.val.label • f (g.perm i) (Eliminate.turned (1,g) x) =
      g.sign i • f i x) (v : Label a b →₀ ℝ) :
    linearCombination ℝ (f (g.perm i)) (turnList (1,g) v) =
      g.sign i • linearCombination ℝ (f i) v := by
  rw [turnList,Finsupp.linearCombination_apply _ v,Finsupp.sum,map_sum,
    Finsupp.linearCombination_apply _ v,Finsupp.sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul,map_smul,Finsupp.linearCombination_single,one_smul]
  change v x • (factor g x.val.label • f (g.perm i) (Eliminate.turned (1,g) x)) = _
  rw [hf,smul_comm]

theorem orbit
    (hf : ∀ g : Signed (Fin 2), ∀ i (x : Label a b),
      factor g x.val.label • f (g.perm i) (Eliminate.turned (1,g) x) = g.sign i • f i x) :
    Covariant (turn s e) (fun i j =>
      linearCombination ℝ (f i) (averaged s.system s.orthogonal e c j)) := by
  intro g i j
  have he := combine f g i (hf g i) (averaged s.system s.orthogonal e c j)
  rw [turnList_averaged,map_sum] at he
  refine Eq.trans ?_ he
  exact Finset.sum_congr rfl fun k _ => (map_smul _ _ _).symm

end Color

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
