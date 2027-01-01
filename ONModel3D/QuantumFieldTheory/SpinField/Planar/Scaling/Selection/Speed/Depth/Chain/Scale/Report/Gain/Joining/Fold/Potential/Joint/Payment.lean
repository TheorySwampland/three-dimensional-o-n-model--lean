module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Testing
import Mathlib.Tactic.Positivity

/-! Pay for the common signed rows at the center and its successor, using only the two local radii. -/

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
open Meet.Taylor (table)

def Measured (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ) (F : Laws A X S)
    (s : ℕ) (x : X) (i : ℕ) {n : ℕ} (hn : n ≤ S s) (k r : ℕ) (C : ℝ) :=
  Measures (table (q s i) (positive (hq s i) hκ) (box n)) k r C
    (rows (positive (hq s i) hκ) (fun d => F s x d i) hn)

omit [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem Measured.raise {s i r : ℕ} {x : X} {hn : n ≤ S s} {B C : ℝ}
    (h : Measured hκ hq F s x i hn k r B) (hC : B ≤ C) :
    Measured hκ hq F s x i hn k r C :=
  Measures.mono h hC

include b ha hr in
theorem paid (k : ℕ) :
    ∃ r : ℕ, 2 ≤ r ∧ ∀ M : ℕ, 1 ≤ M → ∃ C ≥ (0:ℝ), ∀ᶠ s in l,
      ∀ x, ‖x‖ ≤ 1 → ∀ {n : ℕ} (hn : n ≤ S s), n ≤ combine (panel a M s) m →
      ∀ i : ℕ, R s ≤ i → i ≤ R s+1 → Measured hκ hq F s x i hn k r (factor a C s) := by
  obtain ⟨r,d,hr₀,h⟩ := Advance.common_cost b k
  obtain ⟨B,hB,h⟩ := h 1 one_pos
  have hB' := zero_lt_one.trans_le hB
  have h₀ := one_le_mul_of_one_le_of_one_le hB (Real.one_le_exp zero_le_one)
  refine ⟨r,hr₀,fun M hM => ?_⟩
  obtain ⟨C,hC,hp₀⟩ := growth ha
    (show 0 < ((k:ℝ)+1)^2*(B*exp 1) by positivity)
    (fine_bound ha (Shift.Scale.panel_bound ha M) m) d
  refine ⟨C,hC,?_⟩
  filter_upwards [h,room_time ha hr hM,hp₀] with s hs₁ hs₂ hs₃ x hx n hn hu i hi hi'
  have he : discount 1 (((i-1:ℕ):ℤ)-R s) ≤ exp 1 := by
    unfold discount
    have hle : (((i-1:ℕ):ℤ)-R s).natAbs ≤ 1 := by omega
    simpa only [one_mul,Nat.cast_one] using Real.exp_le_exp.mpr
      (Nat.cast_le.mpr hle : ((((i-1:ℕ):ℤ)-R s).natAbs:ℝ) ≤ ((1:ℕ):ℝ))
  have hf (j : ℕ) (hj : j < k) : Reverse.Cost (q s i) r d (B*exp 1) (F s x j i) := by
    have hh := (hs₁ x hx (i-1) (by omega) j hj).mono
      (mul_nonneg hB'.le (Meet.Green.discount_pos ..).le) le_rfl le_rfl
      (mul_le_mul_of_nonneg_left he hB'.le)
    rwa [show i-1+1 = i by omega] at hh
  have hw : Measured hκ hq F s x i hn k r (((k:ℝ)+1)^2*(B*exp 1)*(1+n)^d) :=
    rows_measures (positive (hq s i) hκ) (fun j => F s x j i) hn
      (by omega : 0 < r) h₀ hf
  have hc : ((k:ℝ)+1)^2*(B*exp 1)*(1+n)^d ≤ factor a C s :=
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (Nat.cast_le.mpr hu)) _)
      (by positivity)).trans hs₃.2
  intro E g hg
  exact hw.raise hc hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert
end
