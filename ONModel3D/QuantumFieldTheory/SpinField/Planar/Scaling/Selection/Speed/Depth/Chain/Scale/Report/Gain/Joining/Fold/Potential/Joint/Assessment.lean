module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Scale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Control the correction and both weights on the outer panel at every requested precision. -/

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
open Real (exp exp_pos add_one_le_exp)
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
open scoped Topology

variable (b : Jet.Series l R β hc hκ hq hh D hN hs u w r₀ Y F)
    (hp : Update.Ring.Physical ν η)
    (ht : ∀ᶠ s in l, ∀ i < 2*R s, Step ν hc (q s i) (q s (i+1)) η)
    (ha : PositiveScale l a)
    (hr : window a =o[l] fun s => (R s:ℝ))
    (hS : ∀ U : ℕ, ∀ᶠ s in l, radius a U s ≤ S s)
    {M B : ℕ} {E : ℝ}

open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Marginal.Sheet (Ready)

variable (hν : IsFreeBoundaryState betaChi ν)
    (ht' : ∀ᶠ s in l, ∀ i < 2*R s, Step ν hc (q s i) (q s (i+1)) (display hν).choose)

include b hp ht ha hr hν ht' in
theorem sheet_at (k r : ℕ) (hr' : 0 < r) (hM : 1 ≤ M) :
    ∃ C ≥ (0:ℝ), ∀ E ≥ (0:ℝ), ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 →
      Ready hc (positive (hq s (R s)) hκ) (positive (hq s (R s+1)) hκ)
        (fun i => layers hκ (hq s) (Y s x) i (R s))
        (fun i => layers hκ (hq s) (Y s x) i (R s+1))
        (Shift.outer (panel a M s)) k r (tolerance a E s) (factor a C s) := by
  obtain ⟨c,hc₀,d,hw⟩ := Marginal.Series.result b hν hp ht ht' k r hr'
  obtain ⟨Z,hZ,h⟩ := hw 1 one_pos
  have hg := growth ha hZ (Shift.Scale.panel_bound ha M) d
  have h₁ := decays (j := id) ha hr hM (f := R) (fun _ => min_le_left ..) hc₀
  have h₂ := decays (j := id) ha hr hM (f := panel a M)
    (fun _ => (min_le_right ..).trans (Nat.div_le_self _ _)) hc₀
  have he := hg.times (h₁.add h₂ ha)
  obtain ⟨C,hC,hg⟩ := hg
  refine ⟨C,hC,fun E hE => ?_⟩
  filter_upwards [h,room_time ha hr hM,enough (j := id) ha hr hM Z,hg,he E hE]
    with s hs₁ hs₂ hs₃ hs₄ hs₅ x hx
  have hN₀ : Z ≤ (panel a M s:ℝ) :=
    hs₃.trans (Nat.cast_le.mpr ((min_le_right ..).trans (Nat.div_le_self _ _)))
  have ht₀ := hs₁ x hx (R s) (by omega) (by omega) hN₀
    (Advance.Forward.visible A (panel a M s))
  simp only [central_discount,mul_one] at ht₀
  exact Ready.mono _ _ _ ht₀ hs₅.2 hs₄.2

include ha in
theorem reserve (k : ℕ) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) :
    ∃ U ≥ (0:ℝ), ∀ᶠ s in l, 32 ≤ factor a U s ∧
      ((k:ℝ)+1)*exp (window a s) ≤ factor a U s ∧
      factor a C s ≤ factor a U s ∧ factor a D s ≤ factor a U s := by
  have hx : Bounded l a (fun s => exp (window a s)) := by
    simpa only [one_mul] using Shift.Scale.positive l a zero_le_one
  have hk := (Shift.Scale.constant ha (by positivity : 0 ≤ (k:ℝ)+1)).mul hx
  obtain ⟨U,hU,hu⟩ := Shift.Scale.simultaneous ha
    ((Shift.Scale.constant ha (by norm_num : (0:ℝ) ≤ 32)).add hk ha)
    ((Shift.Scale.positive l a hC).add (Shift.Scale.positive l a hD) ha)
  refine ⟨U,hU,?_⟩
  filter_upwards [hu] with s hs₀
  exact ⟨(le_add_of_nonneg_right (by positivity)).trans hs₀.1,
    (le_add_of_nonneg_left (by norm_num)).trans hs₀.1,
    (le_add_of_nonneg_right (exp_pos _).le).trans hs₀.2,
    (le_add_of_nonneg_left (exp_pos _).le).trans hs₀.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert
end
