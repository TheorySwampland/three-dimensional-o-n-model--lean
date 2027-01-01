module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Center.Place
import Mathlib.Tactic.Linarith

/-! Use the native estimate at the successor on one common moment order for every coefficient to be tested. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Green (discount)
open Meet.Reading (positive)
open Recovery.Letter.Restart.Symmetry (Group3)
open Actual.Jet (Fields Laws Solvers layers point)
open Selection.Speed.Depth.Radial.Magnetic.Word.Arm (Sampling)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
open Real (exp)
open scoped Classical

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {N m n k : ℕ}
    {K : Channel (width m) A} {κ r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {g l : Filter ℕ} {R S j : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y V : Fields X q} {F T : Laws A X S} {w : Solvers q S X} {ξ : X}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {a : ℕ → ℝ}

open Asymptotics WordJet
open Meet (window PositiveScale)
open Shift.Scale (Bounded Rapid panel radius factor)
open Recovery.Layer.Band.Tree (combine le_combine)
open Recovery.Letter (Word)
open Advance.Forward (span enough decays growth central_discount)
open Advance (panel_read)
open Actual.Update.Ring (Step)
open PowerSeries (coeff)
open Coordinate.Center (Native At)
open scoped Topology

variable (b : Jet.Series l R β hc hκ hq hh D hN hs u w r₀ Y F)
    (hp : Update.Ring.Physical ν η)
    (ht : ∀ᶠ s in l, ∀ i < 2*R s, Step ν hc (q s i) (q s (i+1)) η)
    (ha : PositiveScale l a)
    (hr : window a =o[l] fun s => (R s:ℝ))
    (hS : ∀ U : ℕ, ∀ᶠ s in l, radius a U s ≤ S s)
    {M B : ℕ} {E : ℝ}

include ha hr hS in
omit [Nonempty A] [NormedSpace ℝ X] in
theorem native_at (h : Native l hκ hq (fun s => R s+1) Y F k) :
    ∃ t : ℕ, 2 ≤ t ∧ ∀ M : ℕ, 1 ≤ M → ∀ E ≥ (0:ℝ), ∀ᶠ s in l,
      At hκ hq (fun s => R s+1) Y F s (panel a M s) k t (tolerance a E s/2) := by
  obtain ⟨t,P,d,L,ht,hP,Z,hZ,c,hc,h⟩ := h
  refine ⟨t,ht,fun M hM E hE => ?_⟩
  have hz := (growth ha hZ (Horizon.outer_bound ha M P) d).times
    (decays (j := id) (f := span R id a M) ha hr hM (fun _ => le_rfl) hc)
  have hh := (Shift.Scale.constant ha (by norm_num : (0:ℝ) ≤ 2)).times hz
  filter_upwards [h,Advance.Forward.space (j := id) ha hS M P,
    enough (j := id) ha hr hM L,hh E hE] with s he hs₀ hl hq₀ hn x hx
  have hu : span R id a M s ≤ R s := min_le_left ..
  have hv : span R id a M s ≤ panel a M s := (min_le_right ..).trans (Nat.div_le_self _ _)
  have ht := he x hx _ _ _ hn (Nat.cast_le.mp hl) (hu.trans (Nat.le_succ _)) hv le_rfl hs₀
  intro D hD g hg
  exact (ht D hD g hg).trans (mul_le_mul_of_nonneg_left
    ((le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr (by rw [mul_comm]; exact hq₀.2))
    (zero_le_one.trans hD))

include ha hr hS in
omit [Nonempty A] [NormedSpace ℝ X] in
theorem native_all (h : ∀ d, Native l hκ hq (fun s => R s+1) Y F d) (k : ℕ) :
    ∃ t : ℕ, 2 ≤ t ∧ ∀ M : ℕ, 1 ≤ M → ∀ E ≥ (0:ℝ), ∀ᶠ s in l, ∀ d ≤ k,
      At hκ hq (fun s => R s+1) Y F s (panel a M s) d t (tolerance a E s) := by
  choose t ht hw using fun d => native_at ha hr hS (h d)
  let r := (range (k+1)).sup t
  have hm (d : ℕ) (hd : d ≤ k) : t d ≤ r := le_sup (mem_range_succ_iff.mpr hd)
  refine ⟨r,(ht k).trans (hm k le_rfl),fun M hM E hE => ?_⟩
  filter_upwards [(eventually_all_finset (range (k+1))).mpr
    (fun d _ => hw d M hM E hE)] with s he d hd
  exact (he d (mem_range_succ_iff.mpr hd)).weaken
    (lt_of_lt_of_le (by decide) (ht d)) (hm d hd) (by rw [mul_div_cancel₀ _ (by norm_num)])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert
end
