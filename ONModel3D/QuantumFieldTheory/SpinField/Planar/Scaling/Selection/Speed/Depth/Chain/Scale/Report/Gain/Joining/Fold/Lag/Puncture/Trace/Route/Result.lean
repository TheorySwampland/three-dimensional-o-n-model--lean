module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Trace.Route.Sequence
import Mathlib.Tactic.Positivity

/-! The common terminal predictions enjoy power decay of their antisymmetric area. The error depends on the gross uniform price only through the adjustable transfer tolerance. -/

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

def tail (k : ℕ) (η K : ℝ) := 11^(k+1)*penalty k η K

variable {D σ : ℝ}
set_option maxHeartbeats 2200000 in
theorem result (s : Available w Q Y k L γ η M N₁)
    (hN : 2 ≤ N) (hγ : 0 < γ) (he : 0 ≤ η) (hM : 1 ≤ M) (hcost : 18*M ≤ exp (ε*w.q))
    (hD : 16 ≤ D) (hlim : Estimate.Limit ν w.exponent σ k M N₁ (M*w.W) D)
    (u : Placed m N j l p) (v : Placed m N j R p) (hd : D*l ≤ R)
    (hB : 0 ≤ B) (hb : 1 ≤ B*unit ν L R) (ht : η*gross j K ≤ 1)
    {f g : Fin 2 → (Y l u).Out → Direction}
    (hf : Trial Q k γ η (Y l u) X f K) (hg : Trial Q k γ η (Y l u) Z g K)
    (hF : ∀ i, (Y l u).charge.mass k γ (f i) ≤ B*unit ν L l)
    (hG : ∀ i, (Y l u).charge.mass k γ (g i) ≤ B*unit ν L l) :
    ∃ f' g' : Fin 2 → (Y R v).Out → Direction,
      Trial Q k γ η (Y R v) X f' (gross j K) ∧
      Trial Q k γ η (Y R v) Z g' (gross j K) ∧ ∀ i,
      Wedge.area Q (Y R v).kernel k γ (f' i) (g' i) ≤
        (price w j B * unit ν L R)^2*((l:ℝ)/R)^σ + tail k η (gross j K) := by
  have hl : 0 < l := by have := u.room.minimum; omega
  have hR : 16*l ≤ R := by
    exact_mod_cast (mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg l)).trans hd
  obtain ⟨f',hf'⟩ := family s hN he hM hcost u v hB hb ht hf hF
  obtain ⟨g',hg'⟩ := family s hN he hM hcost u v hB hb ht hg hG
  refine ⟨f' R hR le_rfl,g' R hR le_rfl,(hf' R hR le_rfl).toTrial,
    (hg' R hR le_rfl).toTrial,fun i => ?_⟩
  have hu (d : ℕ) (h : l ≤ d) (h' : d ≤ R) : Position m (j^N) d p :=
    Initial.position hN (Initial.reduced v h' (u.room.fits.trans h))
  have hh := sequence s hγ he (zero_le_one.trans hM) hf' hg' i
  have h₁ := hlim (by unfold penalty; positivity) hl hu hh hd hR
  rw [cost,Wedge.previous_succ] at h₁
  exact h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace.Route
end
