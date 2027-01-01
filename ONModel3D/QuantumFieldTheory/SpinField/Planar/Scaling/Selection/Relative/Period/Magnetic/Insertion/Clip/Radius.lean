module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Annulus.Series
import Mathlib.Tactic.Abel

/-! Use the same dimensionless hole on every diagram. At each original pin it is the lower edge of the last included shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Clip

open Network Network.Flow
open Network.Flow.Mark (Book Space word token)
open Network.Flow.Mark.Book (sphere)
open QFTInfra.Foundation (Point radius)
open Insertion.Tree (Branch Template)
open Insertion.Tree.Route (packet hit)
open Finset
open scoped Classical

open Network.Flow.Room (Cut Proper Inside Enclosure LocalAt socket)
open Network.Flow.Mark.Tree (nodes mem_nodes)
variable {κ T : Type} {F : Network.Flow.Frame κ} {N : Tuning κ} {q g : Sphere}
    {w v : Family} {n : ℕ} {a : Fin w.1} {y : Point 2}

variable [AddCommMonoid T]

def At (F : Network.Flow.Frame κ) (N : Tuning κ) (y : Point 2) (f : Mark.Leg → T) : Prop :=
  ∀ l, f l ≠ 0 → radius (y-l.1) ≤ F.pit N (l.1,l.2.1)

variable (F N n)

def width (F : Network.Flow.Frame κ) (N : Tuning κ) (n : ℕ) := (F.period^(N.core+N.hollow))⁻¹ * (F.ratio.val^n)⁻¹

theorem width_pos : 0 < width F N n :=
  mul_pos (inv_pos.mpr (pow_pos F.period_pos _)) (inv_pos.mpr (pow_pos F.ratio.property _))

theorem width_apply (g : Sphere) :
    width F N n * g.2.val = shrinking (F.pit N g) F.ratio.val n :=
  mul_right_comm _ _ _

theorem width_le (g : Sphere) : width F N n * g.2.val ≤ F.pit N g := by
  rw [width_apply,shrinking]
  exact mul_le_of_le_one_right (resize (F.finer _) g).2.property.le
    (inv_le_one_of_one_le₀ (one_le_pow₀ F.ratio_ge))

open Filter Topology

theorem width_limit : Tendsto (width F N) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall (width_pos F N)⟩
  exact shrinking_limit _ (B := F.ratio.val) (one_lt_pow₀ F.period_gt F.long_pos)

def countAt (F : Network.Flow.Frame κ) (N : Tuning κ) (n : ℕ) (y : Point 2) (l : Mark.Leg) :=
  if width F N n * l.2.1.val < radius (y-l.1) then (0:ℕ) else 1

theorem countAt_local (y : Point 2) : At F N y (countAt F N n y) := by
  intro l h
  have hr : radius (y-l.1) ≤ width F N n * l.2.1.val :=
    le_of_not_gt (fun hl => h (ite_eq_left hl))
  exact hr.trans (width_le F N n (l.1,l.2.1))

theorem countAt_zero (y : Point 2) (l : Mark.Leg) :
    countAt F N n y l = 0 ↔ width F N n * l.2.1.val < radius (y-l.1) := by
  unfold countAt
  split <;> simp_all

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Clip
end
