module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Symmetry

/-! Orthogonal changes of template coordinates preserve the measured color pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Recovery.Letter.Restart.Symmetry (Signed)
open scoped Matrix Classical

namespace Color

variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
    {M : Signed (Fin 2) → Matrix κ κ ℝ} {N : Fin 2 → κ → ℝ} {W : Fin 2 → κ → J}

def Orthogonal (M : Signed (Fin 2) → Matrix κ κ ℝ) : Prop :=
  ∀ g i j, ∑ k, M g k i * M g k j = if i = j then 1 else 0

def Covariant (M : Signed (Fin 2) → Matrix κ κ ℝ) (W : Fin 2 → κ → J) : Prop :=
  ∀ g c i, ∑ j, M g i j • W (g.perm c) j = g.sign c • W c i

def pair (N : Fin 2 → κ → ℝ) (W : Fin 2 → κ → J) (c i : Fin 2) : J :=
  ∑ j, N c j • W i j

theorem dot (h : Orthogonal M) (g : Signed (Fin 2)) (u : κ → ℝ) (v : κ → J) :
    ∑ i, (∑ j, M g i j • u j) • (∑ j, M g i j • v j) =
      ∑ i, u i • v i := by
  simp only [smul_eq_mul,Finset.sum_smul]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  have he (i k) : (M g i j * u j) • M g i k • v k =
      (M g i j * M g i k) • u j • v k := by
    rw [smul_smul,smul_smul,mul_right_comm]
  conv_lhs =>
    arg 2
    ext k
    rw [Finset.sum_congr rfl (fun i _ => he i k),← Finset.sum_smul,h g]
  simp [ite_smul]

theorem covariance (h : Orthogonal M) (hn : Covariant M N) (hw : Covariant M W)
    (g : Signed (Fin 2)) (a c : Fin 2) :
    pair N W (g.perm a) (g.perm c) = (g.sign a * g.sign c) • pair N W a c := by
  rw [pair,← dot h g,pair,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hn g a,hw g c,smul_eq_mul,smul_smul,smul_smul,mul_right_comm]

end Color

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
