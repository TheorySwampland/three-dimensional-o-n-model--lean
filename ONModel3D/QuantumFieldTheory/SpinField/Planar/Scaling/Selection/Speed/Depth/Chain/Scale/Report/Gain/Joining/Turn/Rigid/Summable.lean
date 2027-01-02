module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Sampled

/-! Each endpoint contact is summed using its actual measured table. The resulting scalar sum is the physical exterior response with its restored mark factor. -/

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

include hs hv in
theorem contact_sums (hc : 1 ≤ c) (δ : ℝ) (a : Wide) (p : Fiber G u r X)
    (f : Table.Map (Site × Fiber G u r X)) :
    HasSum (fun n => ∑ i : Contact.Key G d, ∑ x ∈ points p.val,
      Address.charge δ T a c i.1 i.2 (drive M e v i t) f p.val n x)
      (Transfer.amount c p.val * ∑ i : Contact.Key G d,
        Contact.exterior M W₀ (net c a f) (v t) (Contact.move e.ends i.1) i.2
          (fun m => Address.atPoint δ m p) p.val) := by
  rw [mul_sum]
  apply hasSum_sum
  intro i _
  have h := Address.charge_sum δ hs (q := drive M e v i t) le_rfl hc a i.1 i.2 p f
  rw [Address.correction_read δ a p f _ (net_pay hc a f) hs hc e M v i t (hv i)] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
