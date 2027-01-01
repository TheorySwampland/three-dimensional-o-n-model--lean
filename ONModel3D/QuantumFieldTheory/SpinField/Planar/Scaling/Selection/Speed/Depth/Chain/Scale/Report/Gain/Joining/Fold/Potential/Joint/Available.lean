module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Assessment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Reverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Local
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Choose the input moment, the panel size and the growth price before requesting a precision. -/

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

open Chain.Scale.Report.Gain.Carrier.Balance (display)

variable (hν : IsFreeBoundaryState betaChi ν)
    (ht' : ∀ᶠ s in l, ∀ i < 2*R s, Step ν hc (q s i) (q s (i+1)) (display hν).choose)
    (hnative : ∀ k, Native l hκ hq (fun s => R s+1) Y F k)

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 4096 in
include b hp ht ha hr hS hν ht' hnative in
theorem available (k B : ℕ) :
    ∃ t r z M : ℕ, 2 ≤ t ∧ 2 ≤ r ∧ 2*(2*(2*(2*r))) ≤ z ∧
      ∃ D₀ ≥ (0:ℝ), ∃ C ≥ (0:ℝ), ∀ E ≥ (0:ℝ), ∀ᶠ s in l,
      32 ≤ factor a C s ∧ ((k:ℝ)+1)*exp (window a s) ≤ factor a C s ∧
      ∃ hN : combine (panel a M s) m ≤ S s, ∀ n ≤ radius a B s,
        n ≤ panel a M s/4 ∧ ∃ hn : combine n m ≤ panel a M s/2,
        ∀ x, ‖x‖ ≤ 1 →
          Panel hκ hq hc R Y F s x hN hn k t r z (exp (window a s))
            (factor a D₀ s) (factor a C s) (tolerance a E s) := by
  obtain ⟨r,hr₀,hpaid⟩ := paid b ha hr k
  obtain ⟨t,ht₀,hbase⟩ := native_all ha hr hS hnative k
  obtain ⟨z₀,P,hz₀,hback⟩ := reverse_all b hp ht ha hr k
  obtain ⟨z₁,Q,hz₁,hclip⟩ := clipped_at b hp ht ha hr k (max (2*(2*r)) t) (by omega)
  obtain ⟨M,hM,hroom⟩ := Advance.Forward.room ha B m (max P Q)
  obtain ⟨D₀,hD₀,hclip⟩ := hclip M hM
  obtain ⟨C₀,hC₀,hpaid⟩ := hpaid M hM
  obtain ⟨C₁,hC₁,hsheet⟩ := sheet_at b hp ht ha hr hν ht' k r (by omega) hM
  obtain ⟨C,hC,hcost⟩ := reserve ha k hC₀ hC₁
  let z := max (max z₀ z₁) (2*(2*(2*(2*r))))
  have hz : z₀ ≤ z := (le_max_left ..).trans (le_max_left ..)
  have hz' : z₁ ≤ z := (le_max_right ..).trans (le_max_left ..)
  refine ⟨t,r,z,M,ht₀,hr₀,le_max_right ..,D₀,hD₀,C,hC,fun E hE => ?_⟩
  have ht₁ := (Shift.Scale.constant ha (by norm_num : (0:ℝ) ≤ 2)).mul
    ((Shift.Scale.constant ha (by positivity : 0 ≤ (k:ℝ)+1)).mul (Shift.Scale.positive l a hD₀))
  obtain ⟨E₀,hE₀,hpay⟩ := pay ha ht₁ hE
  filter_upwards [hcost,hpaid,hroom,fine_fit ha hS M m,
    hbase M hM E₀ hE₀,hsheet E hE,hback M hM E hE,hclip E hE,hpay,ha.large]
    with s hu hprice hroom hN hT hL hR hC' hE' htime
  have hN' := (le_combine (panel a M s) m).trans hN
  have hd : 1 ≤ ((k:ℝ)+1)*factor a D₀ s :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg _))
      (Real.one_le_exp (mul_nonneg hD₀ (zero_le_one.trans htime)))
  refine ⟨hu.1,hu.2.1,hN,fun n hn => ?_⟩
  obtain ⟨hn₀,hn₁,hn₂⟩ := hroom n hn
  refine ⟨hn₁,hn₀,fun x hx => ?_⟩
  have h₀ : Measured hκ hq F s x (R s) hN k r (factor a C₀ s) := hprice x hx hN le_rfl (R s) le_rfl (Nat.le_succ _)
  have h₁ : Measured hκ hq F s x (R s+1) hN' k r (factor a C₀ s) := hprice x hx hN' (le_combine _ m) (R s+1) (Nat.le_succ _) le_rfl
  have h₂ := Marginal.Sheet.Ready.mono _ _ _ (hL x hx) le_rfl hu.2.2.2
  refine panel_of_tests (hc := hc) (hκ := hκ) (hq := hq) (R := R) (Y := Y)
    (F := F) (z := z) hN hn₀ (by omega) (by omega)
    hd hE' (h₀.raise hu.2.2.1) (h₁.raise hu.2.2.1) h₂ hx hT ?_ ?_
  · intro d hd g hg
    have hp₀ := ((Nat.mul_le_mul_right _ (le_max_left P Q)).trans hn₂).trans
      (Nat.div_le_self _ 2)
    exact hR x hx (hn₀.trans (Nat.div_le_self _ 2)) hN' hp₀ d hd g
      (hg.mono le_rfl hz le_rfl)
  intro g hg
  exact hC' x hx hn₀ ((Nat.mul_le_mul_right _ (le_max_right P Q)).trans hn₂) g
    (hg.mono le_rfl hz' le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert
end
