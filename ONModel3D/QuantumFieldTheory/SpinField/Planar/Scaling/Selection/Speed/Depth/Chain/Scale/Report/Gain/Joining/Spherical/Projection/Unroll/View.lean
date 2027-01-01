module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Context

/-! Separate the scalar value of a partial arm from the row
that will be tested at its next sphere. Both are evaluated
on the original charts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

namespace Unroll

open Network Network.Flow
open Critical (Spacing)
open Mixed (Graph)
open Registration
open Registration.Arm (Anchor)
open Atlas (Cell)
open Letter.Period.Magnetic (N)

variable {κ : Type} {F : Frame κ} {M : Model F} {K τ : ℝ}
    {t : Spacing} {n b m : ℕ} {v : Atlas.Space}
    (h : Patch.Link M K τ t n b m)

local notation "B" => F.ratio.val
local notation "δ" => (1/((n*b:ℕ):ℝ))
local notation "σ" => (1/(n:ℝ))

open Network.Flow.Mark (Book)
variable [Fintype κ] {o : F.Tables} {l : Grade.Gain F o} {book : Book κ}
    {η : Wide} {C A Δ : ℝ}
    (p : Grade.Sample l book η C A Δ) (z : Anchor v) (O : Graph)

def current (i j : ℕ) (g : Graph) : Graph :=
  Arm.grow v z (pitch h (i+1)) j g

def value (i j : ℕ) (g : Graph) :=
  let w := Patch.union (current h z i j g) O
  w.value (Graph.chosen M.guard B w) book p.L p.D F

def row (i j : ℕ) (g : Graph) (k : κ) :=
  ∑ r, (F.ends.left k r * Patch.correction F t p.δ r) *
    (Patch.union (current h z i j g) (Patch.image z (pitch h (i+j+1)) t
      (F.ends.outer r))).value z.pole book p.L p.D F

def seed (i : ℕ) (r : Fin F.ends.count) : Graph :=
  Patch.image z (pitch h (i+1)) t (F.ends.inner r)

def front (i j : ℕ) : (κ → ℝ) →ₗ[ℝ] ℝ where
  toFun y := ∑ k, y k * ∑ r, (F.ends.right k r * Patch.factor F t p.δ r) *
    value h p z O (i+1) j (seed h z i r)
  map_add' x y := by simp only [Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' c y := by simp only [Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc,RingHom.id_apply]

variable {O}

theorem reset (he : F.ends = book.ends) (ho : Outside h v O)
    {i j : ℕ} {g : Graph} (hg : Inside h v i g) (hj : i+j < m) :
    value h p z O i j g = value h p z O i (j+1) g + front h p z O (i+j) 0 (p.D (row h p z i j g)) :=
  Patch.mark_step p he z (setup h ho hg hj)

end Unroll

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
