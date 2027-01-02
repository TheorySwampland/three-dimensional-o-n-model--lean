module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Sample

/-! The measured reference estimates and mixed signs are uniform
in the marker. Pick the displaced child and its unshifted parent,
then calibrate all positions of the book without a union bound. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive

open Critical Finset Real Reference TreeJet WordJet PowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter.Restart.Symmetry (Group3)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open Meet.Mixing (mean)
open Restore.Terminal (parent)
open Exchange.Cost (Rate)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {m k s j P L n₀ : ℕ} {x : X}
    {ν : State} {α C H M Z e B D ε χ : ℝ} {K : Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {lab : Fin 2 → A → ℝ} {U : ℤ → Expansion ℕ A X}
    {q₁ q₀ : Letters A} {ρ τ r : Spacing} {p : Site} {t : Rate k}
    {w : Expense.Price ν m t.high}

local notation "d" => Layout.diameter (inner ρ) τ r
local notation "S" => box (Survey.extentBox m j)
local notation "l" => (-(j:ℤ))
local notation "n₁" => Layout.height τ r
local notation "n₂" => Layout.height τ (parent m r)

set_option maxHeartbeats 2400000 in
theorem survey (hr : Ready m j n₀ τ ρ r) (hp : ‖p‖ ≤ width m)
    (hc : Meet.Mixing.Interior K) (hb : Baseline U s l) (hq : Baseline U s (l+1))
    (hu : Consistent U s l) (hu' : Consistent U s (l+1))
    (he : ∀ T, Profile.base ∘ Profile.test U s l («S» := T) = mean q₁ T)
    (he' : ∀ T, Profile.base ∘ Profile.test U s (l+1) («S» := T) = mean q₀ T)
    (ha : Growth ν α C) (hM : 0 ≤ M) (hH : 0 < H) (hrel : Exchange.Cost.Relative ν H)
    (hm : Expense.Marked β lab) (hZ : 1 ≤ Z) (hz : ∀ i z, |lab i z| ≤ Z)
    (hcap : Expense.exponent C M (2*Z) m ≤ t.cap)
    (ht : Terms t j P Z (Exchange.Cost.ratio C H M (inner ρ)) e B D ε χ)
    (hproj : Exchange.Window.Project hc β t w Z e j) (hl : w.Late j Z)
    (hw : Expense.Stage w hc β j k L (t.r j) (t.τ j) (table hb S x))
    (hctx : Exchange.Window.Resources K t j hb x)
    (hs : Signed K (table hb S x) lab q₁ q₀ n₀)
    (hc₀ : Estimate ν lab q₀ U s (l+1) x k (j-1) (combine m L) n₂ t.high M)
    (hc₁ : Estimate ν lab q₁ U s l x k j L n₁ t.high M)
    (hg : Scale m j r → exp (log (width m)/2*j) ≤ d) :
    Samples hr hp hc hb x lab ht.budget.late.bounds := by
  intro y hy i
  let a := Layout.mark 0 τ (parent m r) y i
  let b := Layout.mark p τ r y i
  let z := hr.location hp hy i
  have hsign : Exchange.Assembly.Sign K (table hb S x) lab n₂
      (divisor lab U s l x n₁) (divisor lab U s (l+1) x n₂) :=
    hs (a := n₂) (b := n₁) hr.raised z.distance.lower z.distance.upper
      (divisor_zero he' lab x n₂) (divisor_zero he lab x n₁)
  exact trial (a := a) (b := b) (ρ := inner ρ) (p := t) (w := w) (G := Scale m j r)
    (U := U) (K := K) (lab := lab) (s := s) (n := l) (x := x) (j := j)
    (v := q₁) (v' := q₀) (β := β) (L := L) (M := M) (Z := Z) (P := P)
    z hc hb hq hu hu' he he' hr.parent.upper
    ha hM hH hrel hm hZ hz hcap ht hproj hl hw hctx hsign hc₀ hc₁ hg
    (fun _ => TreeJet.Layout.report m j d (Layout.point p r y)) i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive
