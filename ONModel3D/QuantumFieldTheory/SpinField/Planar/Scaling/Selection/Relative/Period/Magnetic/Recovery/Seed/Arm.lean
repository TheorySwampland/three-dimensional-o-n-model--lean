module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Unweight.Grade
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Column

/-! Changing the table cost preserves the readings of the inner column, term by term. The argument does not require a bounded identification of the full spaces of measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q v s b : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a c : Spacing}

open Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration
open Network.Flow.Slot (Room arm armLabel point)
open scoped Ring

variable [Fintype κ] {G : Network.Flow.Frame κ} {γ τ : ℝ}
    {η : Wide} (h : Room F q η γ) (h' : Room G v η γ)
    (p : Flow.Slot.Placement F q) (p' : Flow.Slot.Placement G v)
    (hτ : 1 ≤ τ)


def armRead (e : Ends κ) (x : κ → ℝ) (V : Family → ℝ) :=
  ∑ i, x i * ∑ j, e.right i j * V ((e.inner j).at e.unit Network.Flow.Frame.unit)

theorem column_sum (L : Mass F q →L[ℝ] ℝ) (V : Family → ℝ)
    (hL : ∀ w : Flow.Slot.Local F q, L (point η w) = V w.val) (x : κ → ℝ) (n : ℕ) :
    L (h.advance n (p.column η x)) =
      armRead F.ends x (fun w => γ^(n+1) * V (arm F n w)) := by
  simp only [Flow.Slot.Placement.column_apply,map_sum,map_smul,h.advance_point,
    smul_eq_mul,hL]
  rfl

omit [Fintype κ] in
theorem same_arm (hp : G.period = F.period) (hl : G.long = F.long) (n : ℕ) :
    arm G n = arm F n := by
  have hg (j : ℕ) : Flow.Slot.scale G j = Flow.Slot.scale F j := by
    apply Subtype.ext
    rw [Flow.Slot.scale_val,Flow.Slot.scale_val]
    change ((G.period^G.long)^j)⁻¹ = ((F.period^F.long)^j)⁻¹
    rw [hp,hl]
  funext w
  simp only [Flow.Slot.arm,hg]

theorem compare_column (hp : G.period = F.period) (hl : G.long = F.long)
    (he : G.ends = F.ends) (L : Mass F q →L[ℝ] ℝ) (K : Mass G v →L[ℝ] ℝ)
    (V : Family → ℝ)
    (hL : ∀ w : Flow.Slot.Local F q, L (point η w) = V w.val)
    (hK : ∀ w : Flow.Slot.Local G v, K (point η w) = V w.val)
    (x : κ → ℝ) (n : ℕ) :
    K (h'.advance n (p'.column η x)) = L (h.advance n (p.column η x)) := by
  rw [column_sum h' p' K V hK,column_sum h p L V hL,he,same_arm hp hl]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
