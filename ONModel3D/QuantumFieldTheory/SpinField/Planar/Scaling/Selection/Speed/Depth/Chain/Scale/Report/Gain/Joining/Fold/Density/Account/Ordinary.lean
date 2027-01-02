module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Transition.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Scope.Room
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-! Use a single input moment and support ratio for all coefficients of every unmarked reverse reading. -/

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

set_option maxHeartbeats 1800000 in
include b hr ht in
theorem ordinary (k : ℕ) :
    ∃ r P : ℕ, 2 ≤ r ∧ ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in l,
      ∀ x, ‖x‖ ≤ 1 → ∀ i < 2*R s, ∀ {n M : ℕ} (hn : n ≤ M) (hm : M ≤ S s),
      P*(1+n) ≤ M → Rate (q s i) k r (C*discount 1 (i-R s)*exp (-(c*M)))
        (fun g => panel_read hκ hq F s x i (hn.trans hm) g -
          panel_read hκ hq F s x (i+1) hm (projection hc (p s i) (U s x i) hn g)) := by
  induction k with
  | zero =>
    obtain ⟨r,P,hr',c,hc',h⟩ := Advance.reverse_bound b hr ht 0
    obtain ⟨C,hC,h⟩ := h 1 one_pos
    refine ⟨r,P,hr',c,hc',C,hC,?_⟩
    filter_upwards [h] with s hs x hx i hi n M hn hm hP f E hE hf j hj
    rw [Nat.eq_zero_of_le_zero hj,map_sub]
    exact hs x hx i hi hn hm hP hE hf
  | succ k ih =>
    obtain ⟨r,P,hr',c,hc',h⟩ := Advance.reverse_bound b hr ht (k+1)
    obtain ⟨C,hC,h⟩ := h 1 one_pos
    obtain ⟨r',P',_,d,hd,B,hB,h'⟩ := ih
    refine ⟨max r r',max P P',hr'.trans (le_max_left ..),
      min c d,lt_min hc' hd,C+B,add_pos hC hB,?_⟩
    filter_upwards [h,h'] with s hs hs' x hx i hi n M hn hm hP f E hE hf j hj
    have hd₀ := discount_pos 1 ((i:ℤ)-R s)
    rcases hj.eq_or_lt with rfl|hj
    · rw [map_sub]
      refine (hs x hx i hi hn hm ((Nat.mul_le_mul_right _ (le_max_left ..)).trans hP)
        hE (hf.mono le_rfl (le_max_left ..) le_rfl)).trans ?_
      gcongr
      · exact le_add_of_nonneg_right hB.le
      exact min_le_left ..
    refine (hs' x hx i hi hn hm ((Nat.mul_le_mul_right _ (le_max_right ..)).trans hP)
      hE (hf.mono (Nat.le_succ _) (le_max_right ..) le_rfl) j (Nat.le_of_lt_succ hj)).trans ?_
    gcongr
    · exact le_add_of_nonneg_left hC.le
    exact min_le_right ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Account
end
