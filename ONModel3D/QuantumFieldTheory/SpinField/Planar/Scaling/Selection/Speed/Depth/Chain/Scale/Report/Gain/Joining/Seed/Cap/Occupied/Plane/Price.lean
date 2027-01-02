module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Extent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Prepared
import Mathlib.Tactic.Ring

/-! Use the selected high occurrence price and the weak frame at the same ratio, including the precise gain per mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Network Network.Flow MeasureTheory Critical Spherical
open QFTInfra.Foundation (Point)
open Mark.Tree (nodes mem_nodes nodes_join)
open Letter.Period.Magnetic.Placement (Layout stack place inside_place)
open Mixed (Graph)
open Projection.Registration (Model)
open Lens (View Away)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {u b B d : ℝ} {c : Point 2}
    {w z : Network.Flow.Family} {M : Projection.Registration.Model F}
    {r U : ℝ} {v : View F c r}

open Real (exp)
open Mixed.Magnetic (mark)
open Projection.Registration.Model (extent)
variable {o : F.Tables} (l : Grade.Gain F o) {η θ : Wide} {ζ : ℝ}

def premium (F : Frame κ) (ζ : ℝ) := exp (ζ * (gapRate F.ratio.val * tail))

def amplify (w : Network.Flow.Family) := l.a ^ count w.2

theorem amplify_pos (w : Network.Flow.Family) : 0 < amplify l w :=
  pow_pos (zero_lt_one.trans_le l.one) _

theorem tally (hm : M.mark = mark l η) (k : ℕ) :
    l.a^k * M.mark^k = markPrice F.ratio.val ^ k * exp ((k:ℝ)*η.val) := by
  have h := zero_lt_one.trans_le l.one
  have he : l.a * M.mark = markPrice F.ratio.val * exp η.val := by
    rw [hm,mark,← mul_assoc,mul_div_cancel₀ _ h.ne']
  rw [← mul_pow,he,mul_pow,Real.exp_natCast_mul]

theorem below (he : F.ratio.val = G.ratio.val) (hC : M.cost ≤ G.cost)
    (hm : M.mark = mark l η) (hζ : 0 < ζ) (h : 32^3 * ζ + η.val ≤ θ.val)
    (hx : ∀ i, QFTInfra.Foundation.radius (w.2 i).center ≤ 2) :
    amplify l w * (Lens.light M ζ hζ).price 2 (chart w) ≤
      premium F ζ * Slot.price G θ.val w := by
  let k := count w.2
  let f := ζ * extent F (chart w) 2
  calc
    _ = M.cost^w.1 * (l.a^k*M.mark^k) * exp f := by
      change l.a^k * (M.cost^w.1 * M.mark^k * exp f) = _
      ring
    _ = M.cost^w.1 * markPrice F.ratio.val^k * exp (f + (k:ℝ)*η.val) := by
      rw [tally l hm,Real.exp_add]
      ring
    _ ≤ G.cost^w.1 * markPrice F.ratio.val^k *
        exp (ζ * (gapRate F.ratio.val * tail) + θ.val * Slot.size G w) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ M.cost_pos.le hC _)
        (pow_pos (markPrice_pos F.ratio.property) _).le)
        (Real.exp_le_exp.mpr (total_le hζ h he hx)) (Real.exp_pos _).le
        (mul_pos (pow_pos G.cost_pos _) (pow_pos (markPrice_pos F.ratio.property) _)).le
    _ = _ := by
      rw [Real.exp_add,premium,Slot.price,he]
      unfold k
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end
