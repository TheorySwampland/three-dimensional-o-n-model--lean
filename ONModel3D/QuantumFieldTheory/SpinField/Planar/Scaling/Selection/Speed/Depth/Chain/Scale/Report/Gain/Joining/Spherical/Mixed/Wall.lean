module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Split

/-! Identify the finite cut program with the recursive evaluation
of the transported projectors at their original level indices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Speed.Depth.Radial.Magnetic.Word
open Network
variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (b : Book κ) (L : Space J →ₗ[J] J) (D : Module.End J (κ → J))
    (B : Spacing) {s : Diagram.Shape} (x p : Diagram.Data s)
    (z : Diagram.Chain s → Atlas.Space) (w : Atlas.Space)

variable [Fintype κ]

def project (u : Atlas.Space) (q : Sphere) (y : Space J) :=
  y - strips L D (lift J u w ∘ b.front J q) (lift J u w ∘ b.rear J q) y

def chain (u : Atlas.Space) (q : Sphere) (y : Space J) : ℕ → Space J
  | 0 => y
  | n+1 => project b L D w u (Book.sphere B q n) (chain u q y n)

theorem wall (i : Diagram.Chain s) (P : Cut.Program (Cut.Atom s) (Cut.Key s κ)) (n : ℕ) :
    Source.value L (token J ∘ labels b B x p z w) (Book.key D)
      (Cut.Wall.packet ((b.scheme s).wall i) P n) =
      chain b L D B w (z i) (x.2 i)
        (Source.value L (token J ∘ labels b B x p z w) (Book.key D) P) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Cut.Wall.packet,Source.erase,chain,project,ih]
    simp only [inward,outward]
    rfl

def localRule : Diagram.Branch s → Space J → Space J
  | .inl i, y => token J (p.1 i) * y
  | .inr i, y => chain b L D B w (z i) (x.2 i) y (s.2.2 i+1)

def rule : Item → Space J → Space J :=
  Function.extend (Tree.item p) (localRule b L D B x p z w) (fun _ => id)

theorem compatible (hi : Function.Injective (Tree.item p)) :
    Source.Compatible L (token J ∘ labels b B x p z w) (Book.key D)
      (rule b L D B x p z w) (b.scheme s) p := by
  have he (i : Diagram.Branch s) :
      rule b L D B x p z w (Tree.item p i) = localRule b L D B x p z w i :=
    hi.extend_apply _ _ _
  refine ⟨?_,?_⟩
  · intro i
    change rule b L D B x p z w (Tree.item p (.inl i)) 1 = _
    rw [he,localRule,mul_one]
    rfl
  intro i P
  change rule b L D B x p z w (Tree.item p (.inr i)) _ = _
  rw [he,localRule,wall]

theorem chain_apply (u : Atlas.Space) (q : Sphere) (y : Space J) (n : ℕ) :
    chain b L D B w u q (lift J u w y) n =
      lift J u w (b.packet (induced L u w) D B q y n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chain,project,Book.packet,Book.erase,ih]
    simp only [strips,map_sub,map_sum,map_smul,Function.comp_apply,induced,
      LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_mul (lift J u w)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
