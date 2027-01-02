module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Trace.Weight.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Trace.Route.Result
import Mathlib.Tactic.Positivity

/-! Scale the inserted input up to the same first moment as the uninserted one. The terminal comparison is pulled back to both original observables before pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace.Route

open Real Filter WordJet
open Expense (Price Position)
open Wedge (unit unit_pos)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open TreeJet.Elevation (height)
open Relay.Layout (Placed)
open scoped Classical Topology

variable {ν : State} {m j d a l R N L n k : ℕ} {α C ε M K B η : ℝ} {p : Site}
    {w : Price ν m ε}

open TreeJet (Model)
open Selection.Observation.Estimate
attribute [local instance] Ring.finite

variable {A : Type} [Fintype A] {S : Finset Site} {Q : Model (↥S → A)}
    {Y : ∀ d, Placed m N j d p → Ring A S} {N₁ γ : ℝ}
    {X Z : Fin 2 → (↥S → A) → Direction}

variable {D σ c : ℝ}

set_option maxHeartbeats 2100000 in
theorem weighted (s : Available w Q Y k L γ η M N₁)
    (hN : 2 ≤ N) (hγ : 0 < γ) (he : 0 ≤ η) (hM : 1 ≤ M) (hcost : 18*M ≤ exp (ε*w.q))
    (hD : 16 ≤ D) (hlim : Estimate.Limit ν w.exponent σ k M N₁ (M*w.W) D)
    (u : Placed m N j l p) (v : Placed m N j R p) (hd : D*l ≤ R)
    (hc : 1 ≤ c) (hB : 0 ≤ B) (hb : 1 ≤ B*unit ν L R) (ht : η*gross j (c*K) ≤ 1)
    {f g : Fin 2 → (Y l u).Out → Direction}
    (hf : Trial Q k γ η (Y l u) X f K) (hg : Trial Q k γ η (Y l u) Z g K)
    (hF : ∀ i, (Y l u).charge.mass k γ (f i) ≤ c⁻¹*(B*unit ν L l))
    (hG : ∀ i, (Y l u).charge.mass k γ (g i) ≤ B*unit ν L l) :
    ∃ f' g' : Fin 2 → (Y R v).Out → Direction,
      Trial Q k γ η (Y R v) X f' (gross j (c*K)) ∧
      Trial Q k γ η (Y R v) Z g' (gross j (c*K)) ∧ ∀ i,
      Wedge.area Q (Y R v).kernel k γ (f' i) (g' i) ≤
        c⁻¹*((price w j B * unit ν L R)^2*((l:ℝ)/R)^σ + tail k η (gross j (c*K))) := by
  have hc' := zero_lt_one.trans_le hc
  have hg' := hg.raise he (le_mul_of_one_le_left (hg.tested 0).link.left.nonneg hc)
  have hh (i : Fin 2) : (Y l u).charge.mass k γ (scale c f i) ≤ B*unit ν L l := by
    rw [mass_scale _ _ _ f hc'.le]
    exact (le_inv_mul_iff₀ hc').mp (hF i)
  obtain ⟨a,b,ha,hb',hv⟩ := result s hN hγ he hM hcost hD hlim u v hd hB hb ht
    (hf.scale_by hc'.le) hg' hh hG
  have h₁ := ha.scale_by (inv_nonneg.mpr hc'.le)
  rw [undo hc'] at h₁
  refine ⟨scale c⁻¹ a,b,h₁.raise he ?_,hb',fun i => ?_⟩
  · exact mul_le_of_le_one_left (ha.tested 0).link.left.nonneg (inv_le_one_of_one_le₀ hc)
  exact (area_scale Q (Y R v) k γ a b (inv_nonneg.mpr hc'.le) i).trans
    (mul_le_mul_of_nonneg_left (hv i) (inv_nonneg.mpr hc'.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace.Route
end
