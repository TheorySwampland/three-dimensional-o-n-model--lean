module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.EndpointSum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Summable

/-! Covariance of the complete calibrated contact on the common real arc, including the infinite geometric correction at every labelled endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid

open Finset Network Network.Flow
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3)
open Calibration.Symmetry
open Acceleration.Start
open Acceleration.Start.Transfer (Values amount)
open Acceleration.Support (Fiber Carrier)
open Shield.Frontier.Letter.Activation.Route.Trace.Component
open Address (report)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {T : Tuning κ}
    {X Y : Finset Site} {u r δ c : ℝ} {a : Wide}
    {w w' : Flow.Family} {R : Rigid} {γ : Group3}
    {J J' : Site → Values} {V V' : Values} {x : Item}
set_option maxHeartbeats 900000
open Contact (drive coefficient)
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {o : F.Tables} {y₀ : G.Tables} {d : ℕ} {η : Wide} {M : Motor F T d o}
    {X₀ : ℝ → Table.Map F.Tone} {Y₀ : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c η o y₀ X₀ Y₀}
    {v : ℝ → Fin d → ℝ} {t : ℝ}
    {p : Fiber G u r X} {p' : Fiber G u r Y}
    {f : Table.Map (Site × Fiber G u r X)} {f' : Table.Map (Site × Fiber G u r Y)}
    (hs : Contact.Setup G T u)
local notation "W₀" => Contact.raw F o η X₀ t

variable (hv : ∀ (i : Contact.Key G d) n j, drive M e v i t (n,j,i.2) =
    v t i.2 * (coefficient M (Contact.move e.ends i.1)).form (Contact.raw F o η X₀ t) (n,j,i.2))
    (hM : Near M (Contact.raw F o η X₀ t))
    (he : (nodes p.val).image (Cube.item γ) = nodes p'.val)
    (hJ : ∀ i ∈ nodes p.val, Covariant (turning γ) G u r X Y
      (net c a f (Address.report G u δ r X i))
      (net c a f' (Address.report G u δ r Y (Cube.item γ i))))

include hs hv hM he hJ in
theorem turn_contacts (hc : 1 ≤ c) :
    (∑ i : Contact.Key G d, Contact.exterior M W₀ (net c a f) (v t)
      (Contact.move e.ends i.1) i.2 (fun m => Address.atPoint δ m p) p.val) =
    polarity γ.2 p.val * (∑ i : Contact.Key G d, Contact.exterior M W₀ (net c a f') (v t)
      (Contact.move e.ends i.1) i.2 (fun m => Address.atPoint δ m p') p'.val) := by
  have hl := contact_sums hs hv hc δ a p f
  have hr := (contact_sums hs hv hc δ a p' f').mul_left (polarity γ.2 p.val)
  have h := hl.unique (hr.congr_fun fun n => turn_charge hs hv hM he hJ hc n)
  rw [← amount_match hs.fit p.property.1 p'.property.1 he c,mul_left_comm (polarity ..)] at h
  exact mul_left_cancel₀ (show Transfer.amount c p.val ≠ 0 from
    (pow_pos (one_pos.trans_le hc) _).ne') h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
