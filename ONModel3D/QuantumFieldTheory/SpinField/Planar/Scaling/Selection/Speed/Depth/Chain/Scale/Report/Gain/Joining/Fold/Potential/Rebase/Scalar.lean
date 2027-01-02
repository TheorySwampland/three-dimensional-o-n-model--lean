module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Rebase.Adjust
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Change.Bias
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! At a fixed coefficient the transferred expansion can be centered and canonicalized without changing its summed response. Separate the zeroth transport and all positive responses from the uncentered finite column, retaining a single scalar. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Rebase

open Selection.Speed.Depth.Radial.Magnetic.Actual
open Filter Finset Reference MeasureTheory NonGaussian
open Meet (PositiveScale window)
open Meet.Reading (positive Hilbert)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays advance sharpen)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects Route zeroMean zeroMean_decays
  zeroMean_sum zeroMean_mean sharpen_decays decays_sub)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule NormLE slim_layers)
open Actual.Update (Layers Invariant)
open Actual.Update.Ring (Step input input_le input_two)
open Actual.Residual (slice after Rep scale_slice time_limit next_slice absorb_nat)
open Actual.Overlap (Setting)
open Actual.Stream (fieldError)
open Actual.Physical (Centered)
open Exact (Local Paired Normal Evolves)
open scoped Classical RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2
local notation "Time" => ℕ × ℤ

variable {A : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]
    {m : ℕ} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A}
    {ν : ProbabilityMeasure Ω} {hc : Meet.Mixing.Interior K}
    {κ δ : ℝ} {hκ : 0 < κ} {l : Filter ℕ} {y : ℕ → ℝ} {S : ℕ → ℕ}
    {p q : Time → Letters A} {hp : ∀ s, Lower (p s) κ} {hq : ∀ s, Lower (q s) κ}
    {hh : ∀ i, Homogeneous (q i)} {hhp : ∀ i, Homogeneous (p i)}
    {H V P U T : Time → Layers A} {k n j : ℕ} {B : ℝ}

variable (h : Setting ν δ hc β l y q S) (he : Screen ν δ)
    (hH : Local l y q 6 H) (hU : Local l y q 6 U)

section

include h he hH hU

theorem single_price (hB : 0 < B) (n : ℕ) :
    ∃ e > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in slice l y B,
      Decays (q (after s)) 2 e C
        (increment hc (positive (hq s) hκ) n (H s) (U s)) := by
  have hi : 2 ≤ input n 2 := (input_two n (by decide : 0 < 2)).trans (input_le _ _)
  obtain ⟨a,ha,h₁⟩ := room hH h.positive hi hB
  obtain ⟨b,hb,h₂⟩ := room hU h.positive hi hB
  obtain ⟨e,he',C,hC,ht⟩ := tail he m n 2 (by decide) (lt_min ha hb) one_pos
  refine ⟨e,he',C,hC,?_⟩
  filter_upwards [h.step le_rfl B hB,h₁,h₂] with s hs h₁ h₂
  exact ht hc (positive (hq s) hκ) (positive (hq (after s)) hκ) hs.1
    (h₁.mono le_rfl (min_le_left ..) le_rfl) (h₂.mono le_rfl (min_le_right ..) le_rfl)

set_option maxHeartbeats 1300000 in
theorem single_fixed (hA : Local l y q 6 (fixed hκ hq U)) (hB : 0 < B) (n : ℕ) :
    ∀ᶠ s in slice l y B, Exact.term hc hκ hq H U n s =
      Exact.term hc hκ hq H (fixed hκ hq U) n s := by
  have hi : 2 ≤ input (n+1) 2 := (input_two (n+1) (by decide : 0 < 2)).trans (input_le _ _)
  obtain ⟨a,ha,h₁⟩ := room hH h.positive hi hB
  obtain ⟨b,hb,h₂⟩ := room hU h.positive hi hB
  obtain ⟨c,hc',h₃⟩ := room hA h.positive hi hB
  let e := min a (min b c)
  have he' : 0 < e := lt_min ha (lt_min hb hc')
  have he₁ : e ≤ b := (min_le_right ..).trans (min_le_left ..)
  have he₂ : e ≤ c := (min_le_right ..).trans (min_le_right ..)
  obtain ⟨d,hd,C,hC,ht⟩ := tail he m (n+1) 2 (by decide) he' two_pos
  filter_upwards [h.step le_rfl B hB,h₁,h₂,h₃] with s hs h₁ h₂ h₃
  have hH' := h₁.mono le_rfl (show e ≤ a from min_le_left ..) one_le_two
  have hU' := (zeroMean_decays (by omega) h₂).mono le_rfl he₁
    (show (1:ℝ)+1 ≤ 2 by norm_num)
  have hA' := h₃.mono le_rfl he₂ one_le_two
  have hw₁ := ht hc (positive (hq s) hκ) (positive (hq (after s)) hκ) hs.1 hH' hU'
  have hw₂ := ht hc (positive (hq s) hκ) (positive (hq (after s)) hκ) hs.1 hH' hA'
  exact Change.transfer_forward hc (positive (hq s) hκ) (positive (hq (after s)) hκ)
    hs.1.homogeneous hs.1.push he' two_pos hH' hU' hA' (h₂.mono hi he₁ one_le_two)
    hd hw₁ hw₂

theorem total_fixed (hA : Local l y q 6 (fixed hκ hq U)) (hB : 0 < B) (n : ℕ) :
    ∀ᶠ s in slice l y B, Exact.total hc hκ hq H U n s =
      Exact.total hc hκ hq H (fixed hκ hq U) n s := by
  filter_upwards [(eventually_all_finset (range n)).mpr fun i _ =>
    single_fixed h he hH hU hA hB i] with s hs
  exact sum_congr rfl hs

end

section

include h he hH hU

set_option maxHeartbeats 1700000 in
theorem scalar (hB : 0 < B) (n : ℕ) :
    ∀ᶠ s in slice l y B, ∀ ht : K.push (q s) = q (after s),
      ∃ a : ℝ, summed (q (after s)) (Actual.Whitney.column hc hq hκ (n+1) H U s) -
        (advance (hh s) (positive (hq s) hκ) ht (summed (q s) (U s)) +
          Exact.total hc hκ hq H U n s) = a • (Hilbert.tests (q (after s))).one := by
  induction n with
  | zero =>
    obtain ⟨e,he',E,_,ht⟩ := single_price (hq := hq) (hκ := hκ) h he hH hU hB 0
    obtain ⟨d,hd,hu⟩ := room hU h.positive le_rfl hB
    filter_upwards [ht,hu] with s hs hu hp
    refine ⟨0,?_⟩
    rw [Actual.Whitney.column,sum_range_one,Exact.total,range_zero,sum_empty,add_zero,zero_smul,
      Change.leading hc (positive (hq s) hκ) (positive (hq (after s)) hκ) (hh s) hp hd hu he' hs,
      sub_self]
  | succ n ih =>
    obtain ⟨e,he',E,hE,ht⟩ := single_price (hq := hq) (hκ := hκ) h he hH hU hB (n+1)
    obtain ⟨d,hd,D,hD,hu⟩ := column_price (hq := hq) (hκ := hκ) h he hH hU le_rfl hB (n+1)
    filter_upwards [ih,ht,hu] with s hi hs hu hp
    obtain ⟨a,ha⟩ := hi hp
    obtain ⟨b,hb⟩ := zeroMean_sum (k := 1) he' le_rfl hs
    have hw := Residual.summed_add (k := 1) le_rfl (lt_min hd he')
      (hu.mono le_rfl (min_le_left ..) le_rfl) (hs.mono le_rfl (min_le_right ..) le_rfl)
    have hx : Actual.Whitney.column hc hq hκ (n+1+1) H U s =
        Actual.Whitney.column hc hq hκ (n+1) H U s + increment hc (positive (hq s) hκ) (n+1) (H s) (U s) :=
      body_next hc (positive (hq s) hκ) _ _ _
    refine ⟨a+b,?_⟩
    rw [hx,hw,Exact.total,sum_range_succ,add_smul,← ha,← hb]
    unfold Exact.total Exact.term forward
    abel

theorem scalar_raw (hB : 0 < B) (n : ℕ) :
    ∀ᶠ s in slice l y B, ∀ ht : K.push (q s) = q (after s),
      ∃ a : ℝ, summed (q (after s)) (raw hc hκ hq (n+1) H U s) -
        (fieldError hh hκ hq U s ht - Exact.total hc hκ hq H U n s) =
          a • (Hilbert.tests (q (after s))).one := by
  obtain ⟨_,_,_,_,hu⟩ := raw_price (hq := hq) (hκ := hκ) h he hH hU le_rfl hB (n+1)
  filter_upwards [hu,scalar (hq := hq) (hκ := hκ) (hh := hh) h he hH hU hB n] with s hu hs ht
  obtain ⟨a,ha⟩ := hs ht
  refine ⟨-a,?_⟩
  rw [hu.2,neg_smul,← ha,fieldError]
  abel

theorem scalar_fixed (hA : Local l y q 6 (fixed hκ hq U)) (hB : 0 < B) (n : ℕ) :
    ∀ᶠ s in slice l y B, ∀ ht : K.push (q s) = q (after s),
      ∃ a : ℝ, summed (q (after s)) (raw hc hκ hq (n+1) H U s) -
        (fieldError hh hκ hq (fixed hκ hq U) s ht - Exact.total hc hκ hq H (fixed hκ hq U) n s) =
          a • (Hilbert.tests (q (after s))).one := by
  obtain ⟨d,hd,hu⟩ := room hU h.positive le_rfl (by positivity : 0 < B+1)
  filter_upwards [hu.filter_mono (Residual.subinterval h.positive
    (show B ≤ B+1 from le_add_of_nonneg_right zero_le_one)),(next_slice h.positive B).eventually hu,
    scalar_raw (hh := hh) (hq := hq) (hκ := hκ) h he hH hU hB n,
    total_fixed h he hH hU hA hB n] with s hu hv hs hf ht
  obtain ⟨a,ha⟩ := hs ht
  obtain ⟨b,hb⟩ := Change.advance_bias (positive (hq s) hκ) (hh s) ht hd hu
  obtain ⟨c,hc'⟩ := Change.adjust_constant (positive (hq (after s)) hκ) hd hv
  refine ⟨a+c-b,?_⟩
  rw [← hf,sub_smul,add_smul,← ha,← hb,← hc']
  unfold fieldError fixed
  abel

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Rebase
end
