module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Forward.Ticket
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Center.Native
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Series.Result
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pass from the forward conditional test to the two actual panel readings at a fixed time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Forward

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical
open UniqueCFT.Report (Law)
open Chain.Scale.Report.Gain.Carrier.Balance (attach)
open Filter MeasureTheory NonGaussian Reference
open Meet.Taylor (table)
open Recovery.Layer.Band.Tree (combine le_combine extract)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
open Meet.Green (discount)
open Meet.Reading (positive)
open Jet (Fields Laws Solvers layers point)
open Selection.Speed.Depth.Radial.Magnetic.Word.Arm (Sampling)
open Update.Ring (Step)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Real (exp)
open Posterior (Envelope crop)
open Coordinate.Center (Ticket Native)
open Shift.Scale (Bounded Rapid panel radius)
open Meet (window PositiveScale)
open scoped Topology

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {N m n k : ℕ}
    {K : Channel (width m) A} {κ r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {g l : Filter ℕ} {R S j : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y : Fields X q} {F : Laws A X S} {w : Solvers q S X}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {a : ℕ → ℝ}

variable {s i M t r d : ℕ} {P δ U E B H L : ℝ} {f : Reverse.Test A n} {x : X}

def near (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ) (hc : Meet.Mixing.Interior K)
    (Y : Fields X q) (F : Laws A X S) (s : ℕ) (x : X) (i : ℕ)
    (hn : combine n m ≤ M) (f : Reverse.Test A n) :=
  Posterior.reverse hκ hq hc Y F s x i hn (pushed hc f)

local notation "q₀" => positive (hq s i) hκ
local notation "q₁" => positive (hq s (i+1)) hκ
local notation "H₀" => (fun j => layers hκ (hq s) (Y s x) j i)
local notation "H₁" => (fun j => layers hκ (hq s) (Y s x) j (i+1))
local notation "read₀" => panel_read hκ hq F s x i
local notation "read₁" => panel_read hκ hq F s x (i+1)
local notation "u₀" => near hκ hq hc Y F s x i
local notation "h₂" => Nat.div_le_self M 2

set_option maxHeartbeats 1200000 in
omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem station (hp : K.push (q s i) = q s (i+1)) (hr : 0 < r) (ht : 0 < t)
    (hP : 1 ≤ P) (hF : ∀ j < k, Reverse.Cost (q s (i+1)) r d P (F s x j (i+1)))
    (h : Marginal.Sheet.Ready hc q₀ q₁ H₀ H₁ (Shift.outer M) k r E B)
    (hM : M ≤ S s) (hT : Ticket (q s (i+1)) q₁ M (read₁ hM) H₁ k t δ)
    (hn : combine n m ≤ M/2) (hi : n ≤ M/4) (hf : ∀ u, |f u| ≤ 1)
    (hU : 0 ≤ U) (hu : Posterior.Envelope (q s (i+1)) k t U (u₀ hn f))
    (hg : Posterior.Envelope (q s (i+1)) k (2*(2*r)) H
      (u₀ (hn.trans h₂) f - Posterior.crop h₂ (u₀ hn f)))
    (hb : |coeff k (read₀ (hn.trans ((h₂).trans hM)) (pushed hc f)) -
      coeff k (read₁ ((h₂).trans hM) (u₀ hn f))| ≤ L) :
    |coeff k (read₀ (hn.trans ((h₂).trans hM)) (pushed hc f)) -
      coeff k (read₁ (((le_combine n m).trans hn).trans ((h₂).trans hM))
        (fun z => C (f z)))| ≤
      L + bill k M d P δ (1+((k:ℝ)+1)*U) E B (((k:ℝ)+1)*H) := by
  have h₁ := hu.jet q₁ ht
  have he := ticket hc q₀ q₁ (y := point hκ (hq s) (Y s x) (F s x) i)
    hp hr hP hF h hM hT (hn.trans h₂) hi hf
    (le_add_of_nonneg_right (by positivity : 0 ≤ ((k:ℝ)+1)*U))
    (h₁.mono (le_add_of_nonneg_left zero_le_one)) (hg.jet q₁ (by positivity))
  exact (abs_sub_le _ _ _).trans (add_le_add hb he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Forward
end
