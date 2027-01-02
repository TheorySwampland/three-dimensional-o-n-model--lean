module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Edit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.OriginMap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Address.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Address.Pair
import Mathlib.Tactic.Ring

/-! At a genuine point of the analytic arc, read the charged correction at each depth using the measured near coefficients. The original reporting site stays attached to the old point. -/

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

include hv in
theorem at_charge (δ : ℝ) (a : Wide) (f : Table.Map (Site × Fiber G u r X))
    (w : Flow.Family) (i : Contact.End G) (j : Fin d) (n : ℕ) (z : Item) :
    Address.charge δ T a c i j (drive M e v (i,j) t) f w n z =
      ((c⁻¹)^n * F.ratio.val^n * v t j) *
        (factorAt e.ends M W₀ j n z.color i *
          paid a f (Address.report G u δ r X z) (edit G T i n w z)) := by
  rw [Address.charge,Contact.scalar_move e.period e.long e.ends,Contact.scalar,Contact.sign_move,
    hv (i,j),factorAt]
  simp only [Flow.root]
  ring

include hs hv hM he hJ in
theorem turn_key (hc : 1 ≤ c) (j : Fin d) (n : ℕ) (hx : x ∈ points p.val) :
    (∑ i : Contact.End G,
        Address.charge δ T a c i j (drive M e v (i,j) t) f p.val n x) =
      polarity γ.2 p.val * ∑ i : Contact.End G,
        Address.charge δ T a c i j (drive M e v (i,j) t) f' p'.val n (Cube.item γ x) := by
  have hn : (nodes p.val).image (turning γ).item = nodes p'.val := by
    rw [turned_item,he]
  have ht := hM.edited e.ends hs p.property p'.property hn hx
    (paid_covariant hs.fit hc (hJ x (mem_filter.mp hx).1)) j n
  rw [turned_item] at ht
  simp only [at_charge hv,← mul_sum]
  rw [ht,mul_left_comm]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
