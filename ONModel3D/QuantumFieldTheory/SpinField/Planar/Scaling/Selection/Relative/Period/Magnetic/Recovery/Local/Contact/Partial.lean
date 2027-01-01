module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Contact.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Level.Scalar


/-! The graph partial sums with a common counterterm evaluate to the original physical cost at one decreasing sequence of cutoffs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Contact

open Network Network.Flow MeasureTheory Set Filter
open Flow.Slot (Mass point scale Room)
open Placement (Layout)
open Critical (Spacing)
open UniqueCFT.Rigidity.Arc (Jet)
open QFTInfra.Foundation (Point radius)
open Current.Multiple (norm_le_radius radius_le_norm)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {q u v γ : ℝ} {η : Wide} {k : ℕ}
    {S : Set (Point 2)}


open Module
open Selection.Return.Local.Response
open Power (shift)
open Word (Rule Data Charged Recognizes attach leg)
open Mark.Book (Remote)
attribute [local instance] jetGroup jetSpace jetComplete

variable {n : ℕ} {P : Family → Jet ℂ n} {H : Family → Jet ℂ (n+1)} {D : Data n}
    {P₀ : Probes n F q} {P₁ : Probes n F u} {d : Jet ℂ n}
    {X : Values n (Mass F q)}
    (a : Aperture F q v u k)
    (h₀ : Room F q η γ) (b₀ : Flow.Slot.Placement F q)
    (h : Room F u η γ) (b : Flow.Slot.Placement F u)
    (p : Full.Chart η P₀ P) (p' : Full.Chart η P₁ P)
    (r : Rule F P H D) (hd : Charged F P D d) (hv : Recognizes P₀ D X)
    {O : Family} (ho : Exterior F u O) (hp : Plain O)


variable (i : Fin 2)
local notation "W" => attach O i F.ends.unit

open Link.Sheet (layer)

def first (d : Jet ℂ n) (X : Values n (Mass F q)) :=
  restored a h₀ b₀ (base_ring F (a.positive.trans a.inner)) i d X

def remainder (d : Jet ℂ n) (X : Values n (Mass F q)) :=
  restored a h₀ b₀ (rest_ring F v) i d X

def counter (F : Network.Flow.Frame κ) (v : ℝ) (D : Data n) (m : ℕ) :=
  (1/2:ℝ) • D.pairTest (time F v m)

def partialSum (D : Data n) (d : Jet ℂ n) (X : Values n (Mass F q)) (m : ℕ) :=
  (∑ j ∈ Finset.range m, layer h d j (first a h₀ b₀ i d X)) -
    Power.pure (counter F v D m) (point η (h.centerLeg b i))

include p p' r hd hv ho hp

theorem evaluated (m : ℕ) :
    pair (P₁ O) (layer h d 1 (partialSum a h₀ b₀ h b i D d X m)) =
      innerCost F v P D O i (time F v m) := by
  rw [partialSum,map_sub,map_sum,pair_sub,Level.pair_sum,leg_read h p' ho b i hd hp]
  have ht : block F v (time F v m) = annulus (tip F v) (edge F.ratio.val (tip F v) m) := by
    rw [block,time,div_mul_cancel₀ _ F.ends.unit.property.ne']
  rw [innerCost,ht,← sum_inside h b r ho hp (a.positive.trans a.inner) a.outer]
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun j _ => ?_) ?_
  · rw [layer_add]
    exact annular_read a h₀ b₀ h b p p' r hd hv ho hp i _ (Nat.le_add_right 1 j)
  rw [Data.subtraction,one_smul]
  rfl

theorem bounded_read :
    pair (P₁ O) (remainder a h₀ b₀ i d X) =
      ∫ z in rest F v, D.density W z :=
  (read_restored a h₀ b₀ p p' r hd hv ho hp (rest_ring F v) i).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Contact
end
