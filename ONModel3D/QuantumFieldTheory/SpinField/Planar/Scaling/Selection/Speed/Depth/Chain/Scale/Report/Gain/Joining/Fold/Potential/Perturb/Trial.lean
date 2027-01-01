module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Compare.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Neighbor.Attach
import Mathlib.Tactic.Linarith

/-! The evaluated column perturbation satisfies the signed comparison hypotheses on the original physical panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb

open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Overlap.Neighbor (Position)
open Filter Finset Reference Asymptotics
open Meet (PositiveScale window)
open Meet.Reading (positive Hilbert)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Residual (slice slot after Inside Budget)
open Jet (Fields Laws Series Solvers)
open Word.Arm (Sampling)
open Update.Power (Pair)
open scoped Classical

local notation "Time" => ℕ × ℤ

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {m N n : ℕ} {K : Channel (width m) A}
    {κ r : ℝ} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {β : Group3 →* Equiv.Perm A} {g l : Filter ℕ} {y : ℕ → ℝ}
    {R S j : ℕ → ℕ} {p q : Time → Letters A} {Z : ℕ → ℕ → Letters A}
    {D : Detector A X} {hN : D.sites ⊆ box N} {hs : ∀ s, N ≤ S s}
    {hz : ∀ s i, Lower (Z s i) κ} {hh : ∀ s i, Homogeneous (Z s i)}
    {u : ∀ n, Sampling X (n+1)} {w : Solvers Z S X}
    {Y : Fields X Z} {F : Laws A X S} {x : ℕ → X}
    {hq : ∀ s, Lower (q s) κ} {hq' : ∀ s, Homogeneous (q s)}


open Placement (pair_eq transfer nonlinear_eq move_bound eq_defect)
open MeasureTheory

variable {V : Fields X Z} {T : Laws A X S} {ξ : X} {J : ℕ}

variable (h : Position l g y R j q Z x) (z : Jet.Series g R β hc hκ hz hh D hN hs u w r Y F)
    (b : Column g R β hc hκ hz hh D hN hs ξ Y F V T)

local notation "H" => field hκ hz Y V R j y x n J
local notation "G" => row F T R j y x n J
local notation "U" => force hc hκ hz Y F V T R j y x n J
local notation "S₁" => S ∘ j

open Actual.Polynomial (Converges)
open Chain.Scale.Report.Gain.Carrier (Decays advance)
open Chain.Scale.Report.Gain.Carrier.Balance (ApproxShifts display)

local notation "H₀" => Placement.field hκ hz Y R j y x n
local notation "H₁" => Placement.field hκ hz V R j y x n
local notation "Q₀" => Placement.force hc hκ hz Y F R j y x n
local notation "Q₁" => branch hc hκ hz Y F V T R j y x n
local notation "W₀" => correction hc hκ hz Y V R j y x n

variable [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η B : ℝ} {k : ℕ}

open Real (exp)
open NonGaussian

open Actual.Overlap.Neighbor (converges)
open Actual.Overlap (Trial)
open Residual (next_slice scale_slice subinterval)
variable (hν : IsFreeBoundaryState betaChi ν) (hη : η ≤ (display hν).choose)
    (hr : Update.Ring.Physical ν η)
    (ht : ∀ᶠ s in g, ∀ i < 2*R s, Update.Ring.Step ν hc (Z s i) (Z s (i+1)) η)

include h z b hν hη hr ht

omit [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] in
theorem convergence (hq : ∀ s, Lower (q s) κ) (hq' : ∀ s, Homogeneous (q s))
    (B : ℝ) (hB : 0 < B) :
    ∀ᶠ s in slice l y B, Converges (q (after s)) (U s).1 (summed (q (after s)) (U s).1) := by
  obtain ⟨_,_,_,hu⟩ := drift_control (n := n) h z b hν hη hr ht hq hq' one_le_two 1 hB
  filter_upwards [converges (n := n) h z B hB,branch_sum (n := n) h z b hr (screen hν hη) ht hB,
    hu] with s h₁ h₂ h₃
  rw [force_eq]
  exact output_converges h₁ h₂ h₃.1 _

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 4096 in
theorem forward (hq : ∀ s, Lower (q s) κ) (hq' : ∀ s, Homogeneous (q s))
    (hn : 0 < n) (k : ℕ) (hk : 2 ≤ k) (B : ℝ) (hB : 0 < B) :
    ∃ d > (0:ℝ), ∃ v : ℕ, ∀ᶠ s in slice l y B, ∀ ht : K.push (q s) = q (after s),
      ApproxShifts (hq' (after s)) (positive (hq (after s)) hκ) (2*k) d
        (y s.1^(-(v:ℝ))) (y s.1^n)
        (Stream.fieldError hq' hκ hq H s ht - summed (q (after s)) (U s).1) := by
  have he := screen hν hη
  obtain ⟨a,ha,hu⟩ := priced (hh := hh) (hz := hz) (Y := Y) h hq hq' n (n+1) hB
    (fun s x i t => (Polynomial.force hc hκ (hz s) (Y s x) (F s x) n t i).1)
    (Polynomial.Series.error z n hn k hk)
  obtain ⟨c,hc',hv⟩ := priced (hh := hh) (hz := hz) (Y := V) h hq hq' n (n+1) hB
    (fun s x i t => (column hc hκ (hz s) (Y s x) (F s x) (V s x) (T s x) i n t).1)
    (boundary z b hr he ht n hn k hk)
  obtain ⟨d,hd,v,hw⟩ := drift_control (n := n) h z b hν hη hr ht hq hq' (by omega : 1 ≤ k)
    (n+1) hB
  have hB' : 0 < B+1 := by positivity
  obtain ⟨r₀,hr₀,h₀⟩ := field_price h (fun i => (z.stage i).tame z.built)
    (le_refl 2) n hB'
  obtain ⟨r₁,hr₁,h₁⟩ := field_price h b.tame (le_refl 2) n hB'
  have hy := scale_slice h.scale B
  have hs := subinterval h.scale (show B ≤ B+1 from le_add_of_nonneg_right zero_le_one)
  refine ⟨d,hd,v,?_⟩
  filter_upwards [hu,hv,hw,h₀.filter_mono hs,h₁.filter_mono hs,(next_slice h.scale B).eventually h₀,
    (next_slice h.scale B).eventually h₁,converges (n := n) h z B hB,
    branch_sum (n := n) h z b hr he ht hB,hy.pos,hy.zero.eventually_le_const one_pos,
    Residual.absorb_nat hy (Nat.lt_succ_self n) 5] with s hu hv hw h₀ h₁ h₂ h₃ hu₀ hv₀ hp ht he hstep
  have ha' : |y s.1^J| ≤ 1 := by
    rw [abs_of_pos (pow_pos hp _)]
    exact pow_le_one₀ hp.le ht
  have hc : 0 ≤ y s.1^(-(v:ℝ)) := Real.rpow_nonneg hp.le _
  have htotal := residual_add (positive (hq s) hκ) (hq' s) hstep (by omega : 1 ≤ k)
    ha hc' (Converges.layers hr₀ h₀) (Converges.layers hr₁ h₁) (Converges.layers hr₀ h₂)
    (Converges.layers hr₁ h₃) hu₀ hv₀ hw (hu hstep) (hv hstep) ha' hc
  rw [force_eq]
  change 5 * y s.1^(n+1) ≤ y s.1^n at he
  exact htotal.mono le_rfl le_rfl (by linarith only [he])

theorem trial (hq : ∀ s, Lower (q s) κ) (hq' : ∀ s, Homogeneous (q s))
    (hn : 0 < n) (hJ : n+1 ≤ J*2) :
    Compare.Signed hc β hκ l y hq hq' S₁ H G U n := by
  have hhigh : Trial.Tight hc hκ l y hq S₁ H G U n :=
    tight h z b hr (screen hν hη) ht hq hJ
  exact ⟨small h z b n J,hhigh.lower h.scale,convergence h z b hν hη hr ht hq hq',
    fun B _ => invariant h z b n J B,forward h z b hν hη hr ht hq hq' hn,reverse h z b hq⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb
end
