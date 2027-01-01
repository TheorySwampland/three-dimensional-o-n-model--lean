module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Point.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Reduction

/-! Slide a small representative before shrinking. The result equals shrinking at the displaced position, with the same background measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open Recovery.Local (Window Margin)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q v s b : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a c : Spacing}


open Flow.Slot (scale scale_lattice scale_le_one Room)
open Initial.Window (shrink)
open Recovery.Local.Point (pointMap pointMap_apply)

variable {η : Wide} {γ : ℝ} (r : Room F q η γ) (j l : ℕ)
    {x : Point 2} (hx : ‖x‖ + (scale F j).val*q ≤ q)

def offsetBox : Layout F q q 1 where
  center _ := x
  scale _ := scale F j
  small _ := scale_le_one F j
  period _ := ⟨_,scale_lattice F j⟩
  inside _ := hx
  apart i k h := (h (Subsingleton.elim i k)).elim

def mobile (V : Values n (Mass F q)) : Values n (Mass F q) :=
  fun i => (offsetBox j hx).product η r.fit.one r.upper (fun _ => V i)

def shrinkJet (V : Values n (Mass F q)) : Values n (Mass F q) :=
  fun i => shrink r l (V i)

variable (h : Window F q u k S a) (W : Fin k → Values n (Mass F q))
    (hp : ∃ p : ℤ, a.val = F.period^p) (h₀ : 0 ≤ q)

theorem spacing (F : Network.Flow.Frame κ) (j : ℕ) (hp : ∃ p : ℤ, a.val = F.period^p) :
    ∃ p : ℤ, (a * scale F j).val = F.period^p := by
  obtain ⟨p,hp⟩ := hp
  refine ⟨p + -((F.long*j:ℕ):ℤ),?_⟩
  rw [zpow_add₀ F.period_pos.ne',← hp,← scale_lattice]
  rfl

theorem reduces (F : Network.Flow.Frame κ) (j : ℕ) (a : Spacing) :
    (a * scale F j).val ≤ a.val :=
  mul_le_of_le_one_right a.property.le (scale_le_one F j)

include hp h₀ in
theorem slide (V : Values n (Mass F q)) (y z : S)
    (hz : z.val = y.val + (a * scale F l).val • x) :
    pointMap h η r.fit.one r.upper W y (shrinkJet r l (mobile r j hx V)) =
      pointMap h η r.fit.one r.upper W z (shrinkJet r (j+l) V) := by
  let c := a * scale F l
  have hc := reduces F l a
  have hd : (a * scale F (j+l)).val = c.val * (scale F j).val := by
    change a.val * (scale F (j+l)).val = a.val * (scale F l).val * (scale F j).val
    rw [scale_add,mul_assoc]
  have he : (a * scale F (j+l)).val ≤ c.val :=
    hd.le.trans (mul_le_of_le_one_right c.property.le (scale_le_one F j))
  have hf := spacing F (j+l) hp
  rw [pointMap_apply,pointMap_apply]
  refine (Local.Point.shrink η r.fit.one r.upper h (mobile r j hx V)
    W hc (spacing F l hp) h₀ r l y rfl).trans ?_
  refine Eq.trans ?_ (Local.Point.shrink η r.fit.one r.upper h V
    W (he.trans hc) hf h₀ r (j+l) z rfl).symm
  exact Local.Point.placed η r.fit.one r.upper (h.narrow h₀ hc (spacing F l hp))
    V W he hf h₀ (offsetBox j hx) y z hz hd


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
