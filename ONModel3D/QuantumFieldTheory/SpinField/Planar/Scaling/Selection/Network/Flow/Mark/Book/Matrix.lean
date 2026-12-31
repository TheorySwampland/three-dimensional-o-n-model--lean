module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Similar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Series

/-! Every local wall matrix equals the unit pairing after a common translation and dilation, with the rows and columns in their original order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book

open Speed.Depth.Radial.Magnetic.Word
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (b : Book κ) (L : Space J →ₗ[J] J)

variable [Fintype κ] (D : Module.End J (κ → J)) (F : Frame κ)

variable {F b L} {s : Diagram.Shape}

open Matrix

omit [Fintype κ] in
theorem affine_front (b : Book κ) (J : Type) [CommRing J] [Algebra ℝ J]
    (q : Sphere) (i : κ) :
    affine J q (b.front J Frame.unit i) = b.front J q i := by
  simp only [front,map_sum,map_smul,affine_pattern]

omit [Fintype κ] in
theorem affine_rear (b : Book κ) (J : Type) [CommRing J] [Algebra ℝ J]
    (q : Sphere) (i : κ) :
    affine J q (b.rear J Frame.unit i) = b.rear J q i := by
  simp only [rear,map_sum,map_smul,affine_pattern]

theorem gram_entry_at (he : F.ends = b.ends) (hc : Similar L)
    (q : Sphere) (i j : κ) : L (b.rear J q i * b.front J q j) = entry (gram F L) i j := by
  rw [← affine_front,← affine_rear,← map_mul,hc,front_unit he,rear_unit L he,entry,gram_entry]

variable (F b L)

def matrixAt (x : Diagram.Data s) (i : Diagram.Chain s) (m : ℕ) : Matrix κ κ J :=
  ((b.scheme s).wall i m).matrix (algebraMap ℝ J)
    (fun w => L ((w.map (token J ∘ b.labels F.ratio x)).prod))

theorem value_pair {α β : Type} (a : α → Space J) (g : β → J)
    (P Q : Cut.Program α β) :
    Source.value L a g (P.mul Q) = Source.value L a g P * Source.value L a g Q := by
  rw [Source.value,Cut.Free.value,Cut.Program.value_mul,map_mul]
  rfl

omit [Fintype κ] in
theorem matrixAt_apply (x : Diagram.Data s) (i : Diagram.Chain s) (m : ℕ) (k l : κ) :
    b.matrixAt L F x i m k l = L (b.rear J (sphere F.ratio (x.2 i) m) k *
      b.front J (sphere F.ratio (x.2 i) m) l) := by
  let W := (b.scheme s).wall i m
  let a := token J ∘ b.labels F.ratio x
  let D : Module.End J (κ → J) := 0
  have ha : b.Fixed F.ratio x a := fun _ => rfl
  have ho : (W.outside k).plain := fun _ => rfl
  have hi : (W.inside l).plain := fun _ => rfl
  have h := Source.finish L a (key D) ((W.outside k).mul (W.inside l))
  rw [value_pair,b.rear_wall L D F.ratio x ha,b.front_wall L D F.ratio x ha,
    Cut.Program.finish_eq (ho.mul hi)] at h
  simp only [Source.slot_open] at h
  exact h.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book
end
