module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Feedback
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Ladder

/-! Pass finite template weights and fixed vectors through the measured scalar sums. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open scoped Matrix Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {N : Tuning κ} {Z : Family → J}
    {q : J}

namespace Sums

theorem real {a : ℕ → J} {b : J} (h : Sums a b) (r : ℝ) :
    Sums (fun n => r • a n) (r • b) := by
  intro μ
  simpa only [map_smul,smul_eq_mul] using (h μ).mul_left r

theorem weighted {I : Type} [Fintype I] {a : I → ℕ → J} {b : I → J}
    (h : ∀ i, Sums (a i) (b i)) (c : I → ℝ) :
    Sums (fun n => ∑ i, c i • a i n) (∑ i, c i • b i) :=
  Sums.sum Finset.univ fun i _ => (h i).real (c i)

variable [Fintype κ] {a : ℕ → κ → J} {b : κ → J}

theorem dot (h : ∀ i, Sums (fun n => a n i) (b i)) (v : κ → J) :
    Sums (fun n => a n ⬝ᵥ v) (b ⬝ᵥ v) :=
  Sums.sum Finset.univ fun i _ => (h i).right (v i)

theorem dual (h : ∀ i, Sums (fun n => a n i) (b i)) (v : κ → J) :
    Sums (fun n => v ⬝ᵥ a n) (v ⬝ᵥ b) :=
  Sums.sum Finset.univ fun i _ => (h i).left (v i)

end Sums

namespace Annulus

def inputRow (F : Frame κ) (N : Tuning κ) (c : Fin 2) (f : Rooted → J) (i : κ) : J :=
  ∑ k, F.ends.left i k • f (F.sample N k c)

def outputRow (F : Frame κ) (f : Fin F.ends.count → J) (i : κ) : J :=
  ∑ k, F.ends.right i k • f k

variable [Fintype κ]

def mode (F : Frame κ) (Z : Family → J) (q : J) (D : Matrix κ κ J) (n : ℕ) :=
  q^(n+1) • (bridgeMatrix F Z (n+1) * D)

def Kernel (F : Frame κ) (Z : Family → J) (q : J) (D P : Matrix κ κ J) : Prop :=
  ∀ i j, Sums (fun n => mode F Z q D n i j) (P i j)

theorem Kernel.apply {D P : Matrix κ κ J} (h : Kernel F Z q D P)
    (v : κ → J) (i : κ) :
    Sums (fun n => (mode F Z q D n *ᵥ v) i) ((P *ᵥ v) i) :=
  Sums.dot (a := fun n j => mode F Z q D n i j) (b := P i) (h i) v

end Annulus

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
