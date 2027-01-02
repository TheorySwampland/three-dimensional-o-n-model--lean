module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Address.Located
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Component.Amount

/-! Contact, drift and shell terms preserve the narrower input support, even in a kernel run at the larger aperture. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Cell

open Network Network.Flow Network.Flow.Room MeasureTheory
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Stage Rates)
open Acceleration.Start
open Finset
open scoped NNReal Classical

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
    (A : Seam.Full e s hK hc v u r M m₁ t)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u) (hb : Bulk.Size G u r b)
    (hw : a₀.val < θ.val)

variable {X V Y : Finset Site} {D : Set (Flow.Family × Network.Volume.Space)}
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark)
set_option maxHeartbeats 800000
open Trace.Component
open Network.Flow.Mark.Tree (nodes)
open Filter
open scoped Topology
variable {a : Wide} {ℓ : Filter ℝ} [ℓ.NeBot] {v₀ : ℝ} {i : Site}
  {w : Fiber G u r X} {P : Table.Map (Site × Fiber G u r X)}

variable (hu : v₀ ≤ u) (h₀ : Carrier G v₀ r X w.val)
    (hP : ∀ x (y : Fiber G u r X), Carrier G v₀ r X y.val → P (x,y) = 0)

include hu hP
omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ] in
theorem narrow_test (x : Site) (t : Flow.Family) (ht : Carrier G v₀ r X t) :
    Transfer.Shell.test P x t = 0 := by
  rw [Transfer.Shell.test_eq P _ (ht.enlarge hu (Subset.refl X))]
  exact hP _ _ ht

include h₀
include hs in
theorem narrow_contact (a : Wide) (j : ℕ) (δ : ℝ) :
    N.eval _ ((Address.contact δ A.stage.contact hs hc hw r X).run a j w) P = 0 := by
  let hs' : Contact.Setup G T v₀ := ⟨hs.ample,hs.fit,hs.templates,hu.trans hs.small⟩
  simp only [Address.contact_run,map_sum,_root_.sum_apply]
  refine sum_eq_zero fun i _ => ?_
  apply mul_left_cancel₀ (Slot.price_pos G a.val w.val).ne'
  rw [mul_zero]
  refine (Address.charge_sum δ hs ((A.stage.contact.series i).bound j) hc a i.1 i.2 w P).unique
    (hasSum_zero.congr_fun fun n => sum_eq_zero fun x hx => ?_)
  rw [Address.charge,Trace.Component.paid]
  split
  · rw [hP _ _ (edit_supported hs' i.1 n h₀ hx),mul_zero,mul_zero]
  exact mul_zero _

include h hs in
theorem narrow_legs (a : Wide) (j : ℕ) (δ : ℝ) :
    N.eval _ ((Address.legs A h hs hw δ X).run a j w) P = 0 := by
  let hs' : Contact.Setup G T v₀ := ⟨hs.ample,hs.fit,hs.templates,hu.trans hs.small⟩
  simp only [Address.legs,Bare.add,map_add,_root_.add_apply]
  rw [narrow_contact A hs hw hu h₀ hP a j δ,Address.drift_eval,Address.shell_eval,zero_add]
  simp only [hP _ w h₀,mul_zero,ite_self,sum_const_zero,zero_add]
  refine sum_eq_zero fun m _ => ?_
  split
  · rename_i hm
    exact (Transfer.Shell.law_coeff A.stage.shell
      (NNReal.coe_pos.mp ((norm_nonneg t).trans_lt A.stage.shell_small))
      (RealArc.shell_law e s hK hc v h hs') j).vanish h₀ hm
        (Transfer.Shell.adjust_le a₀ a) _ (narrow_test hu hP _)
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Cell
end
