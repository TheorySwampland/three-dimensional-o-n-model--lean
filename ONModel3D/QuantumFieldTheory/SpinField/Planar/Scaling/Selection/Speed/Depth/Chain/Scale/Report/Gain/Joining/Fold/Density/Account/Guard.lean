module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Account.Full
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Assembly.Screen
import Mathlib.Tactic.GCongr

/-! Use one admissible decay radius throughout the measured segment, uniformly at every retained scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Account

open Filter Finset Reference MeasureTheory NonGaussian
open Actual
open Actual.Update.Power (Pair extract)
open Actual.Jet (point layers following Tame input Fields Laws Solvers)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (positive)
open Meet.Green (discount discount_pos)
open Potential.Posterior (Uniform Envelope)
open Potential.Center (corrected)
open Arm (Sampling)
open Real (exp)
open scoped Classical

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {N m : ℕ}
    {K : Channel (width m) A} {κ r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y V : Fields X q} {F T : Laws A X S} {w : Solvers q S X} {ξ : X}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ}

variable (b : Jet.Series l R β hc hκ hq hh D hN hs u w r₀ Y F)
    (h : Potential.Column l R β hc hκ hq hh D hN hs ξ Y F V T)
    (hr : Update.Ring.Physical ν η)
    (ht : ∀ᶠ s in l, ∀ i < 2*R s, Update.Ring.Step ν hc (q s i) (q s (i+1)) η)

local notation "Z₀" => corrected hκ hq F V
local notation "p" => (fun s i => positive (hq s i) hκ)
local notation "U" => (fun s (x : X) i => point hκ (hq s) (Y s x) (F s x) i)
local notation "W" => (fun s (x : X) i => point hκ (hq s) (Z₀ s x) (T s x) i)

open WordJet (Direction)
open PowerSeries (coeff)
open Potential.Posterior (projection crop)
open Actual.Ancestor.Advance (weighted panel_read)

open Actual.Ancestor
open Actual.Ancestor.Shift.Scale (Bounded Rapid radius bounded_radius rapid_radius constant positive)
open Meet (PositiveScale window)
open Scope (Window)
open Transition (Rate Small)

variable {a : ℕ → ℝ} {u₀ j : ℕ → ℕ}

open Backward (kernel)
open Estimate (Limit)

open Chain.Scale.Report.Gain.Carrier.Balance (display)

variable (hν : IsFreeBoundaryState betaChi ν)
    (ht' : ∀ᶠ s in l, ∀ i < 2*R s, Update.Ring.Step ν hc (q s i) (q s (i+1)) (display hν).choose)

set_option maxHeartbeats 1500000 in
include b ht' in
theorem guard (ha : PositiveScale l a) (b₀ d k r : ℕ) (hr : 0 < r) (B : ℕ) (hB : 1 ≤ B) :
    ∃ Z H, Bounded l a Z ∧ Rapid l a H ∧ ∀ᶠ s in l, 1 ≤ Z s ∧ 0 < H s ∧
      ∀ x, ‖x‖ ≤ 1 → ∀ i < R s, (i:ℝ) ≤ d*window a s →
        ∀ M ≥ radius a (b₀+2) s,
          Assembly.Screen hκ hq s (R s+i) hc (U s x (R s+i)) k r M (B*M) (H s) (Z s) := by
  obtain ⟨δ,hδ,Z,hZ,h₀⟩ := field b ha d k _ (Far.order_two k r)
  obtain ⟨ρ,hρ,h₁⟩ := Assembly.guard (S := S) hκ hq hc hν hr hδ B k
  have hn : Tendsto (radius a (b₀+2)) l atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [ha.window_top.eventually_ge_atTop n,Scope.depth ha b₀ 1] with s hs ht
    rw [Nat.cast_one,one_mul] at ht
    exact Nat.cast_le.mp (hs.trans ht)
  obtain ⟨M₀,hM₀⟩ := eventually_atTop.mp h₁
  refine ⟨Z,_,hZ,rapid_radius ha (show 1 ≤ b₀+2 by omega) hρ,?_⟩
  filter_upwards [h₀,hn.eventually_ge_atTop M₀,ht'] with s h₀ h₁ ht'
  refine ⟨h₀.1,Real.exp_pos _,?_⟩
  intro x hx i hi hd M hM n hm hv G f A D hA hZ hD hg hf he
  have h₂ := hM₀ M (h₁.trans hM) (s := s) (i := R s+i) (U s x (R s+i))
    (ht' _ (by omega)) (h₀.2 x hx i hi.le hd) (Nat.le_mul_of_pos_left M hB)
    le_rfl hm hv hA hZ hD hg hf he
  refine h₂.mono le_rfl le_rfl ?_
  have hp := Far.fee_pos k
  have ha' := zero_lt_one.trans_le hA
  gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Account
end
