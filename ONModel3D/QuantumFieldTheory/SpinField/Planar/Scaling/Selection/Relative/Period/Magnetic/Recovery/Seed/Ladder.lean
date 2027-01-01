module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Arm

/-! Compare the completed ladders after applying the two bounded probes. The geometric summation takes place in the respective local spaces. -/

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


variable {r : ℕ}
local notation "E" => Fin r → ℝ
variable (D : (Fin r → ℝ) →L[ℝ] κ → ℝ)
    (Z : Flow.Seq ((Fin r → ℝ) →L[ℝ] Fin r → ℝ)) (x : Fin r → ℝ)

def ladder : (Fin r → ℝ) →L[ℝ] Mass F q :=
  h.armSum (Flow.spread ((p.column η).comp D) Z)

theorem ladder_sum (L : Mass F q →L[ℝ] ℝ) :
    HasSum (fun n => (2:ℝ)^n * L (h.advance n (p.column η (D (Z n x)))))
      (L (ladder h p D Z x)) := by
  let Y := Flow.spread ((p.column η).comp D) Z
  have ha := Flow.gather_apply h.armTerm_bound (Flow.Slot.Room.budget_sum F) 1 Y
  refine (L.hasSum ((ContinuousLinearMap.apply ℝ (Mass F q) x).hasSum ha)).congr_fun
    fun n => ?_
  have he : h.armTerm n 1 = (2:ℝ)^n • h.advance n := one_smul ℝ _
  simp only [Y,he,Flow.spread_apply,ContinuousLinearMap.apply_apply,ContinuousLinearMap.comp_apply,
    _root_.smul_apply,map_smul,smul_eq_mul]

theorem compare_ladder (hp : G.period = F.period) (hl : G.long = F.long)
    (he : G.ends = F.ends) (L : Mass F q →L[ℝ] ℝ) (K : Mass G v →L[ℝ] ℝ)
    (V : Family → ℝ)
    (hL : ∀ w : Flow.Slot.Local F q, L (point η w) = V w.val)
    (hK : ∀ w : Flow.Slot.Local G v, K (point η w) = V w.val) :
    K (ladder h' p' D Z x) = L (ladder h p D Z x) :=
  (ladder_sum h' p' D Z x K).unique ((ladder_sum h p D Z x L).congr_fun
    fun n => congrArg ((2:ℝ)^n * ·) (compare_column h h' p p' hp hl he L K V hL hK _ n))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
