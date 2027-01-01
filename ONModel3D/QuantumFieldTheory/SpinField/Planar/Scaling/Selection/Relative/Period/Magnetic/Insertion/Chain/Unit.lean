module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Similar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Word.Nodes
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Functional

/-! Normalize each magnetic leg separately. The same map acts before an ordinary observation and before a response measurement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain

open Network Network.Flow
open Network.Flow.Mark (Book Space word token)
open Network.Flow.Mark.Book (sphere)
open QFTInfra.Foundation (Point radius)

open Letter.Period.Magnetic.Short (locations)
open Letter.Period.Magnetic.Short.Free (pins placed placed_center)
open Recovery.Local.Word (Reorders)
open Speed.Depth.Radial.Magnetic.Word.Cut.Free (functional functional_finset)
open scoped Classical
variable {J : Type} [CommRing J] [Algebra ℝ J] (I : Family → Point 2 → J)
    (hi : ∀ {v w : Family}, Reorders v w → ∀ y, I v y = I w y)
    (y : Point 2)

open Critical (Spacing)
open Mark (Leg substitute_single word_induction)
open Letter.Period.Magnetic.Short (units)


def uniform (O : Family) : Family :=
  ⟨O.1,fun i => Sum.inl ((O.2 i).center,Flow.Frame.unit.2,(O.2 i).pin.2.2)⟩

theorem uniform_plain (O : Family) : Plain (uniform O) := fun _ => rfl

theorem uniform_apart (O : Family) : Apart y (uniform O) ↔ Apart y O := Iff.rfl

variable (χ : ℝ → J)

def normalize : Space J →ₐ[J] Space J :=
  Mark.substitute fun z : Leg => χ z.2.1.val • Mark.token J (z.1,Flow.Frame.unit.2,z.2.2)

omit [Algebra ℝ J] in
theorem normalize_token (z : Leg) :
    normalize χ (Mark.token J z) = χ z.2.1.val • Mark.token J (z.1,Flow.Frame.unit.2,z.2.2) := by
  rw [normalize,Mark.token,Speed.Depth.Radial.Magnetic.Word.Cut.Free.token,
    substitute_single,one_smul,Multiset.map_singleton,Multiset.prod_singleton]

omit [Algebra ℝ J] in
theorem normalize_mul (hχ : ∀ x, 0 < x → ∀ y, 0 < y → χ (x*y) = χ x * χ y)
    (z : Point 2) (d a : Spacing) (i : Fin 2) :
    normalize χ (Mark.token J (z,d*a,i)) = χ d.val • normalize χ (Mark.token J (z,a,i)) := by
  rw [normalize_token,normalize_token,smul_smul]
  exact congrArg (· • Mark.token J (z,Flow.Frame.unit.2,i)) (hχ _ d.property _ a.property)

omit [Algebra ℝ J] in
theorem normalize_word (O : Family) :
    normalize χ (word J O) = units χ O • word J (uniform O) := by
  rw [word,map_prod,word,units]
  change _ = (∏ i, χ (O.2 i).first) • (∏ i : Fin O.1,
    Mark.token J ((O.2 i).center,Flow.Frame.unit.2,(O.2 i).pin.2.2))
  rw [← Finset.prod_smul]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [normalize_token]
  change _ = χ (O.2 i).first • Mark.token J ((O.2 i).center,Flow.Frame.unit.2,(O.2 i).pin.2.2)
  cases O.2 i <;> rfl

omit [Algebra ℝ J] in
theorem normalize_read (L : Space J →ₗ[J] J) (hL : ∀ O, Plain O →
    L (word J O) = units χ O * L (word J (uniform O))) (x : Space J) :
    L (normalize χ x) = L x := by
  induction x using word_induction with
  | h w hw => rw [normalize_word,map_smul,smul_eq_mul,← hL w hw]
  | ha y z hy hz => rw [map_add,map_add,map_add,hy,hz]
  | hs r y hy => rw [map_smul,map_smul,map_smul,hy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
