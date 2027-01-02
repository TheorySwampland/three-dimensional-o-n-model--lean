module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Away
import Mathlib.Tactic.Ring

/-! Charge both transported rows against the measured local norm at the same working width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Network Network.Flow MeasureTheory Critical Spherical
open QFTInfra.Foundation (Point)
open Mixed (Graph)
open Mixed.Magnetic (mark)
open Slot (Mass Local price point)
open Lens (Away light View linked)
open Letter.Period.Magnetic.Initial (Tested)
open Real (exp)
open scoped Classical

variable {κ : Type} [Fintype κ] {F G : Frame κ} {o : F.Tables} {l : Grade.Gain F o}
    {b d U r C A Δ ζ K : ℝ} {c : Point 2} {M : Projection.Registration.Model F}
    {s : Mark.Book κ} {η η₀ θ : Wide}
    (p : Grade.Raw l s η C A Δ) (v : View F c r)

theorem pair_cost (hb : b < 1/2) (hp : 2*M.guard ≤ G.protect)
    (he : F.ratio.val = G.ratio.val) (ht : F.period = G.period) (hC : M.cost ≤ G.cost)
    (hu : 0 < U) (hm : M.mark = mark l η₀) (hζ : 0 < ζ)
    (h : 32^3 * ζ + η₀.val ≤ θ.val) (hK : 0 ≤ K)
    (hc : ∀ {g h : Graph}, Away v M U 2 g → Away v M U 2 h →
      |linked p v g h| ≤ K * ((light M ζ hζ).price 2 g * (light M ζ hζ).price 2 h))
    (x y : Local G b) :
    |row p v (margin F U r) (x,y)| ≤ K * premium F ζ ^ 2 *
      (Slot.price G θ.val x.val * Slot.price G θ.val y.val) := by
  let P := light M ζ hζ
  rw [row]
  split
  · rename_i hx
    have h₁ := away hb hp he ht x v hu hx.1
    have h₂ := away hb hp he ht y v hu hx.2
    rw [abs_mul,abs_of_pos (mul_pos (amplify_pos l x.val) (amplify_pos l y.val))]
    refine (mul_le_mul_of_nonneg_left (hc h₁ h₂)
      (mul_pos (amplify_pos l x.val) (amplify_pos l y.val)).le).trans ?_
    have ha (w : Local G b) :
        amplify l w.val * P.price 2 (chart w.val) ≤ premium F ζ * Slot.price G θ.val w.val :=
      below l he hC hm hζ h (small hb hp w)
    calc
      _ = K * ((amplify l x.val * P.price 2 (chart x.val)) *
          (amplify l y.val * P.price 2 (chart y.val))) := by unfold P; ring
      _ ≤ K * ((premium F ζ * Slot.price G θ.val x.val) * (premium F ζ * Slot.price G θ.val y.val)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (ha x) (ha y)
          (mul_pos (amplify_pos _ _) (P.price_pos _ _)).le
          (mul_pos (Real.exp_pos _) (Slot.price_pos _ _ _)).le) hK
      _ = _ := by ring
  rw [abs_zero]
  exact mul_nonneg (mul_nonneg hK (sq_nonneg _))
    (mul_pos (Slot.price_pos _ _ _) (Slot.price_pos _ _ _)).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end
