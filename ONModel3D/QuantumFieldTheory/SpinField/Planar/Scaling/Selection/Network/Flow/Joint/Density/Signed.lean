module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Paint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Polar

/-! The projected shell correction and the point column have identical color covariance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Recovery.Letter.Restart.Symmetry (Signed)
open Letter.Packet.Field.Annulus.Symmetry (factor)
open Mark (Book Interior Space moment Keeps)
open Mark.Orbit (polarity permute abs_polarity abs_sign turned_paint)
open Mobius.Table (Outside)
open Annulus (plain near)
open QFTInfra.Foundation (Point)
open MeasureTheory
open scoped Classical

namespace Color

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {N : Tuning κ} {L : Mark.Space J →ₗ[J] J}
    (b : Book κ) (g : Signed (Fin 2)) (c : Fin 2) (x : Outside)

def SignedAt (I : Family → Point 2 → J) : Prop :=
  ∀ (g : Signed (Fin 2)) w, Interior w → ∀ᵐ y, I w y = polarity g w • I (permute g w) y

private theorem flip {z v : J}
    (h : z = polarity g (plain (root b c x)) • v) :
    Letter.Packet.Field.Annulus.Symmetry.factor g x.val.label • v = g.sign c • z := by
  rw [h,root_polarity,smul_smul,mul_left_comm,← sq,← sq_abs,abs_sign,one_pow,mul_one]

theorem moment_painted (h : ∀ g, Keeps L g) (e : J) :
    Painted b (fun t => e * moment L (plain t)) := by
  intro g c x
  rw [← mul_smul_comm,← mul_smul_comm]
  refine congrArg (e * ·) (flip b g c x ?_)
  erw [root_moment b g c x (h g),root_permute]
  rfl

theorem integrated_painted (h : ∀ g, Keeps L g) {I : Family → Point 2 → J}
    (hi : SignedAt I) (F : Frame κ) (N : Tuning κ) (e m : J) :
    Painted b (sumOf ∘ near F N (moment L) I e m) := by
  intro g c x
  apply flip b g c x
  have he : polarity g (plain (root b c x)) * polarity g (plain (root b c x)) = 1 := by
    rw [← sq,← sq_abs,abs_polarity,one_pow]
  apply sumOf_smul he
  intro n
  have hu := hi g _ (root_interior b c x)
  rw [root_permute] at hu
  have hv := total_eq he (ae_restrict_of_ae (s := Annulus.close F N (root b c x) n) hu)
  change near F N (moment L) I e m (root b c x) n = _ • near F N (moment L) I e m
    (root b (g.perm c) (Eliminate.turned (1,g) x)) n
  rw [near,near,hv,root_moment b g c x (h g),root_permute,mul_smul_comm,
    ← smul_sub,mul_smul_comm]
  rfl

end Color

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
