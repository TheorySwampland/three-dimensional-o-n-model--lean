module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Aperture.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Quiet.Series

/-! Evaluate both apertures against the same prescribed observation. The old legs use its constant-site restrictions, while the new bulk insertions retain their physical address. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Aperture

open Finset Filter
open scoped Classical Topology
open Network Network.Flow Network.Flow.Room MeasureTheory
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Stage Rates)
open Acceleration.Start
open scoped NNReal

variable {κ : Type} {F G : Frame κ} {T : Tuning κ} {a₀ θ : Wide}
    {r u K c : ℝ} {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c a₀ o g x y}
    {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {s : F.Solvable ι T d o W}
    {hK : 0 ≤ K} {hc : 1 ≤ c} {v : ℝ → Fin d → ℝ}
    {b t : ℝ} {M : Rates} {m₁ : ℝ}

variable {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z]
    (A : Seam.Full e s hK hc v u r M m₁ 0)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u) (hb : Bulk.Size G u r b)
    (hw : a₀.val < θ.val)

variable {X Y : Finset Site} {D : Set (Flow.Family × Network.Volume.Space)}

open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (unit)

open Precision.Seed (Bare)
open Acceleration.Support (Fiber)
set_option maxHeartbeats 800000
open Calibration.Parent.Seed.Shell (shell atSite)
open Slot (price price_pos)
open Residue (Expands)
variable {a : Wide}
variable {u₁ : ℝ} {M₁ : Rates} {m₂ : ℝ}
    (A₁ : Seam.Full e s hK hc v u₁ r M₁ m₂ 0)
    (hs₁ : Acceleration.Start.Contact.Setup G T u₁)
    (hb₁ : Bulk.Size G u₁ r b) (hu : u₁ ≤ u)

def commonResponse (e : Acceleration.Start.Local.Repricing F G c a₀ o g x y)
    (s : F.Solvable ι T d o W) (v : ℝ → Fin d → ℝ) (b : ℝ)
    (D : Set (Flow.Family × Network.Volume.Space)) (a : Wide) (w : Fiber G u r X)
    (V : Site → Values) (z : ℝ) :=
  Transfer.amount c w.val * (Seam.Full.response e s v b D z a w V - Seam.Full.response e s v b ∅ z a w V) +
    ((shell X).card : ℝ)⁻¹ * ∑ k ∈ shell X, Transfer.amount c w.val * Seam.Full.response e s v b ∅ z a w (fun _ => V k)

theorem physical_wide (w : Fiber G u₁ r X) (V : Site → Values) :
    commonResponse e s v b D a (wide hu w) V = commonResponse e s v b D a w V := by
  funext z
  simp only [commonResponse,variable_part hu,constant hu]
  rfl

theorem paired (hD : MeasurableSet D) (ha : a₀.val ≤ a.val)
    (w : Fiber G u r X) (f : Table.Map (Site × Fiber G u r X)) (V : Site → Values)
    (hv : ∀ q, Slot.price G a.val q.2.val * f q = Transfer.amount c q.2.val * V q.1 q.2.val) :
    Expands (commonResponse e s v b D a w V)
      (fun j => Slot.price G a.val w.val * N.eval _ ((settled A h hs hb hw hD X).run a j w) f) := by
  filter_upwards [A.forward h hs hb hw hD,A.forward h hs hb hw MeasurableSet.empty]
    with z hd he
  have hsum := hasSum_sum (s := shell X) (fun k _ =>
    he ha w (atSite k f) (fun _ => V k) fun q => by
      rw [Calibration.Parent.Seed.Shell.atSite_apply]
      exact hv (k,q.2))
  have hd₀ := hd ha w f V hv
  have he₀ := he ha w f V hv
  unfold RootPair at hd₀ he₀
  have h₁ := hd₀.sub he₀
  simp only [zero_add] at h₁ hsum
  rw [commonResponse,mul_sub]
  refine (h₁.add (hsum.mul_left ((shell X).card : ℝ)⁻¹)).congr_fun ?_
  intro j
  rw [smul_eq_mul,settled_formula A h hs hb hw hD ha,mul_add,mul_sub,mul_add,mul_sub]
  rw [mul_left_comm (Slot.price G a.val w.val) ((shell X).card : ℝ)⁻¹,
    mul_left_comm (z^j) ((shell X).card : ℝ)⁻¹,mul_sum,mul_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Aperture
end
