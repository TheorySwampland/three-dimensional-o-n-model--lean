module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Ladder

/-! The template columns and rows use the original printed coefficients. Every leg is evaluated with its actual unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark

open scoped Classical

variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]

section

variable {Y : Type} [AddCommGroup Y] [Module J Y]

def fill (x : κ → Y) : (κ → J) →ₗ[J] Y :=
  ∑ i, (LinearMap.proj i : (κ → J) →ₗ[J] J).smulRight (x i)

omit [Algebra ℝ J] in
theorem fill_apply (x : κ → Y) (v : κ → J) : fill x v = ∑ i, v i • x i := by
  rw [fill,LinearMap.sum_apply]
  rfl

omit [Algebra ℝ J] in
theorem fill_single (x : κ → Y) (i : κ) : fill x (Pi.single i (1:J)) = x i := by
  rw [fill_apply]
  simp [Pi.single_apply,ite_smul]

omit [Algebra ℝ J] in
theorem apply_vector (L : (κ → J) →ₗ[J] Y) (v : κ → J) :
    L v = ∑ i, v i • L (Pi.single i 1) := by
  have he : v = ∑ i, v i • (Pi.single i 1 : κ → J) := by
    funext j
    rw [Finset.sum_apply]
    simp [Pi.single_apply]
  conv_lhs => rw [he,map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul _ _ _

omit [Algebra ℝ J] in
theorem vector_ext {L M : (κ → J) →ₗ[J] Y}
    (h : ∀ i, L (Pi.single i 1) = M (Pi.single i 1)) : L = M := by
  apply LinearMap.ext
  intro v
  rw [apply_vector L v,apply_vector M v]
  exact Finset.sum_congr rfl fun i _ => by rw [h]

end

variable (F : Frame κ) (L : Space J →ₗ[J] J)

/-- One linear combination of inner endpoint words. -/
def column (J : Type) [CommRing J] [Algebra ℝ J] (i : κ) : Space J :=
  ∑ j, algebraMap ℝ J (F.ends.right i j) • word J (F.lowWord j)

/-- One linear combination of outer endpoint words. -/
def row (i : κ) : Space J →ₗ[J] J :=
  ∑ j, algebraMap ℝ J (F.ends.left i j) • view L (F.topWord j Frame.unit.2)

def top : Space J →ₗ[J] κ → J := LinearMap.pi (row F L)

/-- The pairing before inversion. -/
def gram : Module.End J (κ → J) := (top F L).comp (fill (column F J))

def panel (D : Module.End J (κ → J)) (hd : ∀ y, gram F L (D y) = y) :
    Chain κ J (Space J) :=
  ⟨radial J F.ratio,fill (column F J),top F L,D,hd⟩

theorem gram_entry (i j : κ) :
    gram F L (Pi.single j 1) i = row F L i (column F J j) := by
  rw [gram,LinearMap.comp_apply,fill_single]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark
end
