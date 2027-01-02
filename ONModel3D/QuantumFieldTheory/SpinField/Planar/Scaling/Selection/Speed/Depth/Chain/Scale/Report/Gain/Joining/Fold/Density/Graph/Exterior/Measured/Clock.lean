module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Border
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Insertion
import Mathlib.Tactic.Abel

/-! Read the finite outer column at the exact period selected by each enlarged sphere. Its two rows use different powers of the long step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured

open Finset Network Network.Flow
open Flow.Mark (Space Book)
open Flow.Mark.Book (sphere)
open Reconcile.Dynamic (erase packet)
open Touch (through rear)
open scoped Matrix Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (F : Frame κ) [Fintype κ] (b : Book κ)
    (L : Space J →ₗ[J] J) (G : Sphere → Matrix κ κ J)
    (U : Sphere → Space J →ₗ[J] J) (g : Sphere) (X : Space J)


omit [Fintype κ] in
theorem move (j : ℕ) :
    resize (F.tone ((F.long*j:ℕ):ℤ)) g = sphere F.ratio g j := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change F.period^((F.long*j:ℕ):ℤ) * g.2.val = g.2.val * (F.period^F.long)^j
  rw [zpow_natCast,pow_mul,mul_comm]

omit [Fintype κ] in
theorem octave (j : ℕ) :
    F.octave (sphere F.ratio g j).2.val = F.octave g.2.val + ((F.long*j:ℕ):ℤ) := by
  rw [← move,add_comm]
  exact Time.octave_scale F _ g.2

def clock (T : ℕ) (t : ℤ) :=
  current F b G U (resize (F.tone t) g) T

theorem stamp (T j : ℕ) :
    clock F b G U g T ((F.long*j:ℕ):ℤ) = current F b G U (sphere F.ratio g j) T := by
  rw [clock,move]

theorem initial (T : ℕ) : clock F b G U g T 0 = current F b G U g T := by
  simpa only [mul_zero,Nat.cast_zero,origin] using stamp F b G U g T 0

def lost (T j : ℕ) : κ → J :=
  current F b G U g T - current F b G U g (T-(j+1))

theorem upper (T : ℕ) :
    clock F b G U g T 0 - ∑ j ∈ range T, clock F b G U g T ((F.long*(j+1):ℕ):ℤ) ᵥ*
      feedback F b L G g j =
    tail F b L G U g T ᵥ* G g - ∑ j ∈ range T,
      lost F b G U (sphere F.ratio g (j+1)) T j ᵥ* feedback F b L G g j := by
  rw [initial,← top F b L G U g T]
  simp only [stamp,lost,Matrix.sub_vecMul,sum_sub_distrib]
  abel

theorem lower (T : ℕ) (h : total F U g T 1 = 0) :
    ∑ j ∈ range T, clock F b G U g T ((F.long*j:ℕ):ℤ) ᵥ* hollow F b L G g j =
    (fun _ => -bare F b L G U g T) + ∑ j ∈ range T,
      lost F b G U (sphere F.ratio g j) T j ᵥ* hollow F b L G g j := by
  rw [← bottom F b L G U g T h]
  simp only [stamp,lost,Matrix.sub_vecMul,sum_sub_distrib]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured
end
