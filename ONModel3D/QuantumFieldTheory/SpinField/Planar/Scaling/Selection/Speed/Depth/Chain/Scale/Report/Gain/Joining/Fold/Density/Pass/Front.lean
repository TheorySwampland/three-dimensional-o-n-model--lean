module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Pass.Journey
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Pass.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Scope.Elapsed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Terminal.Decay

/-! Fix the moment before choosing the terminal time. A common set of complete cells then recovers every test on the observation box, uniformly over unit directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Pass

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

open Meet.Taylor (table)
open Scope (scale reach Span peak)
open Density.Terminal (defect)
open Assembly (need)
open Chain.Scale.Report.Gain.Carrier.Balance (display)

variable {j : ℕ → ℕ} {ε σ : ℝ}
    (hν : IsFreeBoundaryState betaChi ν)
    (hd : ε ≤ (Decay.actual hν).choose)
    (hw : Interior.Windows l ν hc q κ ε (Decay.actual hν).choose_spec.2.choose R)
    (ho : (0:Site) ∉ K.cell) (hm : 0 < m)
    (he : Ancestor.Spatial.Supported ν σ) (hη : η ≤ σ)
    (h₀ : Potential.Screen ν η)
    (ht' : ∀ᶠ s in l, ∀ i < 2*R s, Update.Ring.Step ν hc (q s i) (q s (i+1)) (display hν).choose)
    (hW : Window l (scale j) R S)

local notation "a₀" => scale j

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 6144 in
include b h hr ht hν hd hw ho hm he hη h₀ ht' hW in
theorem front (k e : ℕ) :
    ∃ J : ℕ, 2 ≤ J ∧ ∀ M : ℕ, ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ᶠ s in l,
      let v := radius a₀ e s
      let z := radius a₀ (e+4) s
      let N₀ := Scope.reach m (d*j s) z 0
      ∀ x, ‖x‖ ≤ 1 → ∀ f : Word A v → Direction,
        BoundedJet (table (q s (R s)) (p s (R s)) (box v)) k J 1 f →
        ∀ (hv : v ≤ N₀+j s^2) (hm : N₀+j s^2 ≤ S s),
          |origin hκ hq F T Z₀ s x (R s) (j s^2) k f N₀ hv hm| ≤
            exp (-(M:ℝ)*j s) := by
  obtain ⟨J₁,P,B,hJ₁,hB,hj⟩ := journey b h hr ht hν hd hw ho hm he hη h₀ ht' hW k e
  obtain ⟨J₂,hJ₂,hend⟩ := Terminal.decay b h hν hd hw ho hm hW k e
  refine ⟨max J₁ J₂,hJ₁.trans (le_max_left ..),fun M => ?_⟩
  obtain ⟨d₀,hfin⟩ := hend (M+1)
  refine ⟨d₀,fun d hd' => ?_⟩
  obtain ⟨Δ,hΔ,hstep⟩ := hj d
  filter_upwards [Scope.span hW e m d P (show 1 ≤ B by omega),
    hstep,hfin d hd',Scope.pay hW.live hΔ d M] with s hspan hs hf hp
  intro v z N₀ x hx f htest hv hm'
  obtain ⟨G,hG,hE⟩ := orbit hc hκ hq Y F s x (R s) (d*j s) (crop hspan.origin f)
  have hl := lift (p s (R s)) (by omega) hspan.origin f htest
  rw [← hG] at hl
  have hA := hs hspan x hx hG (Decay.lower hl le_rfl (by omega) (le_max_left ..)) hE
  obtain ⟨hn₀,hs₀⟩ := Scope.room_at hspan hB (Nat.zero_le _)
  have hroom := Scope.room_at hspan hB (le_refl (d*j s))
  rw [Scope.finish] at hroom
  have hsum := Scope.telescope hspan hB hA hn₀ hs₀ hroom.1 hroom.2
  rw [start s x (R s) (j s^2) k hspan.origin hG] at hsum
  have htail := hf x hx hroom.1 hroom.2 G
    (Decay.lower hl le_rfl (by omega) (le_max_right ..)) hE
  exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans hsum)).trans
    ((add_le_add le_rfl htail).trans hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Pass
end
