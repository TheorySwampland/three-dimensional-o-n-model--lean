module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Dynamic.Wall

/-! On a chain the projected complement uses the current matrix at each level, including the levels inside a packet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Dynamic

open Network Network.Flow Network.Flow.Mark
open Critical (Spacing)
open Flow.Mark.Book (sphere)
open scoped Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (b : Book κ) (L : Space J →ₗ[J] J)
    (G : Sphere → Matrix κ κ J) (B : Spacing)
    {s : Diagram.Shape} (x : Diagram.Data s)

variable [Fintype κ]

def erase (q : Sphere) (y : Space J) : Space J :=
  y - ∑ i, (∑ j, G q i j * L (b.rear J q j * y)) • b.front J q i

def packet (q : Sphere) (y : Space J) : ℕ → Space J
  | 0 => y
  | n+1 => erase b L G (sphere B q n) (packet q y n)

def rule : Item → Space J → Space J
  | .inl z, y => token J z * y
  | .inr (z,r,n), y => packet b L G B (z,r) y (n+1)

theorem packet_wall {a : Cut.Atom s → Space J} (ha : b.Fixed B x a)
    (i : Diagram.Chain s) (P : Cut.Program (Cut.Atom s) (Cut.Key s κ)) (n : ℕ) :
    Source.value L a (gate G B x) (Cut.Wall.packet ((b.scheme s).wall i) P n) =
      packet b L G B (x.2 i) (Source.value L a (gate G B x) P) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Cut.Wall.packet,Source.erase,packet,erase,ih]
    simp only [inside b L B x ha,outside b L B x ha]
    rfl

theorem compatible :
    Source.Compatible L (token J ∘ b.labels B x) (gate G B x) (rule b L G B) (b.scheme s) x := by
  constructor
  · intro i
    rw [rule,mul_one]
    rfl
  exact fun i P => (packet_wall b L G B x (fun _ => rfl) i P _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Dynamic
end
