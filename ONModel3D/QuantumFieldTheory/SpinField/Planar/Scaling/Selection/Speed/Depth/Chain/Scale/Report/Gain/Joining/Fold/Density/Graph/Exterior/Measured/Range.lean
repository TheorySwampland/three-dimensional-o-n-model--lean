module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Packet
import Mathlib.Tactic.Abel

/-! A shell functional is evaluated at its physical sphere. The next output begins one shell later, with the unchanged exterior field. -/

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
theorem origin : sphere F.ratio g 0 = g :=
  Prod.ext rfl (Subtype.ext (by change _ * _^0 = _; rw [pow_zero,mul_one]))

omit [Fintype κ] in
theorem following (j : ℕ) :
    sphere F.ratio g (j+1) = resize F.ratio (sphere F.ratio g j) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change g.2.val * F.ratio.val^(j+1) = F.ratio.val * (g.2.val * F.ratio.val^j)
  rw [pow_succ,← mul_assoc,mul_comm]

omit [Fintype κ] in
theorem shift (j : ℕ) :
    sphere F.ratio (resize F.ratio g) j = sphere F.ratio g (j+1) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change F.ratio.val * g.2.val * F.ratio.val^j = g.2.val * F.ratio.val^(j+1)
  rw [mul_comm F.ratio.val,pow_succ',mul_assoc]

def total (T : ℕ) : Space J →ₗ[J] J :=
  ∑ n ∈ range T, U (sphere F.ratio g n)

omit [Fintype κ] [Algebra ℝ J] in
theorem total_step (T : ℕ) :
    total F U g (T+1) = U g + total F U (resize F.ratio g) T := by
  simp only [total,sum_range_succ',origin,shift]
  abel

def row (T : ℕ) (i : κ) : J :=
  total F U (resize F.ratio g) T (b.front J g i)

def current (T : ℕ) : κ → J :=
  row F b U g T ᵥ* G g

def crest (n : ℕ) (i : κ) : J :=
  rear b L (sphere F.ratio g n) i (through F b L G g n X)

def masked (n : ℕ) : J :=
  U (sphere F.ratio g n) (through F b L G g n X)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured
end
