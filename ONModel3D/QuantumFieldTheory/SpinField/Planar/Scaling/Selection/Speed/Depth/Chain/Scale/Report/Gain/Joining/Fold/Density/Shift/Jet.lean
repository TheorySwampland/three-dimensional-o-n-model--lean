module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Shift.Tame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Shift.Expansion

/-! Interpolate the physical column without changing the center. The rare-event estimate is simultaneous over all enlarged boxes beyond the quadratic threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Shift

open Filter Finset Reference MeasureTheory NonGaussian
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update.Power (Pair extract)
open Actual.Update.Ring (Step)
open Actual.Jet (point layers following Tame input Fields Laws Solvers Panel curve)
open Actual.Reverse (normAt)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier.Balance (display crop table_crop)
open Meet.Reading (positive)
open Fold.Potential.Posterior (Envelope)
open Fold.Potential.Center (corrected)
open Fold.Potential (signal Column Screen)
open Word.Arm (Sampling)
open WordJet (Direction)
open Real (exp)
open PowerSeries (coeff)
open Asymptotics
open scoped Classical Topology

local notation "τ" => StatisticalMechanics.move

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] {N m n k a : ℕ}
    {K : Channel (width m) A} {κ r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y V : Fields X q} {F T : Laws A X S} {w₀ : Solvers q S X} {ξ : X}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {L : ℕ → ℝ}

variable (hν : IsFreeBoundaryState betaChi ν)
    (ht : ∀ᶠ s in l, ∀ i < 2*R s, Step ν hc (q s i) (q s (i+1)) (display hν).choose)
    (hL : Tendsto L l atTop) (hR : L =o[l] fun s => (R s:ℝ))

set_option maxHeartbeats 800000 in
include ht hL hR in
theorem jet (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ)
    (hy : ∀ d < n, Tame l R q (following q) (input hκ hq Y F d))
    (hv : ∀ d ≤ n, Tame l R q (following q) (input hκ hq V T d))
    (B : ℝ) (k : ℕ) (hk : 0 < k) (a : ℕ) (ha : 8 ≤ a) :
    Precise l R q L B k (m := m) (a := a) (fun s x i _ _ hf hg =>
      expansion hc (positive (hq s i) hκ) (point hκ (hq s) (Y s x) (F s x) i)
        (point hκ (hq s) (V s x) (T s x) i) n hf hg) := by
  let P (t : ℝ) : Panel A X S := fun s x i =>
    curve (fun d => input hκ hq Y F d s x i) n t
  let W (t : ℝ) : Panel A X S := fun s x i =>
    signal (fun d => input hκ hq V T d s x i) n t
  have hp (t : ℝ) : Tame l R q (following q) (P t) := Tame.curve hy t
  have hw (t : ℝ) : Tame l R q (following q) (W t) :=
    Tame.sum (J := univ) (U := fun (j : Fin n) s x i => t^j.val • input hκ hq V T j.val s x i)
      (fun j _ => (hv _ j.isLt.le).scale _)
  have h₁ := tame hν ht hL hR hκ hq (hv n le_rfl) (hv n le_rfl) B 0 k hk a ha
  have h₂ (d : ℕ) (t : ℝ) := tame hν ht hL hR hκ hq (hp t) (hw t) B (d+1) k hk a ha
  have h₃ := Precise.sum hL hk (range n)
    (F := fun d s x i M u hf hg => extract ((n+1)^2) n
      (fun t => realRow hc hκ hq (P t) (W t) a (d+1) s x i M u hf hg))
    (fun d _ => Precise.extract hL hk (h₂ d) _ _)
  exact h₁.add hL hk h₃

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Shift
end
