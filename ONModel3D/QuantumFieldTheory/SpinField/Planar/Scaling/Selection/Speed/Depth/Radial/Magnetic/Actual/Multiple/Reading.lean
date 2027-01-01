module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple.Reach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift.Rough
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift.Reading
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A positive derivative consumes one parent step. The
amplification of the small translation defect depends only
on the size of the local panel, not its position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple

open Filter Asymptotics Reference MeasureTheory NonGaussian
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Update.Ring (Step Physical)
open Offset (Frame Near gain gain_pos gain_one gain_mono gain_add gain_pow gain_later gain_constant)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Meet.Reading (positive)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m B n t k d a j : ℕ} {K : Channel (width m) A} {q : ℕ → ℕ → Letters A}
    {ν : ProbabilityMeasure Ω} {hc : Meet.Mixing.Interior K} {κ η ε δ : ℝ}
    {l : Filter ℕ} {R S L : ℕ → ℕ} {hq : ∀ s i, Lower (q s i) κ} {hκ : 0 < κ}

open Integrability (Strong Fine Rows)
open Meet.Green (discount discount_pos)
open Update.Dual (Priced reading)
open Update.Ring (input)
open Chain.Scale.Report.Gain.Carrier (Decays)

variable [NormedAddCommGroup X] {V W : Rows A X S} {p : ℕ → ℕ → Letters A}
    {u J D b h : ℕ} {hν : IsFreeBoundaryState betaChi ν}

open Translate (Margin place)
open Update (Layers posterior)
open Update.Ring (span)
open Reverse (Test Row normAt lift normAt_nonneg normAt_mono Cost)
open Chain.Scale.Report.Gain.Carrier.Balance (move_inside add_inside)
open Recovery.Layer.Band.Tree (combine le_combine)
open Critical.Cut (box_subset)
local notation "τ" => StatisticalMechanics.move

variable {r M N o : ℕ} {P Q : Letters A} {F : Reverse.Row A N}
    {H : Layers A} {T E z : ℝ} {v : Site}

variable {q₀ : ℕ → Letters A} {Y : ℕ → Reverse.Row A N} {C : ℝ} {i : ℕ}

open Finset
open Jet (Tame following)
open Offset (field rough)
open Actual.Drift (origin rough_bound)
open Integrability (tariff tariff_nonneg)
open Update.Ring (input_two input_le)

theorem budget (m d B : ℕ) :
    Bound (fun s => tariff m d*(1+(limit B s:ℝ))^(3*d)*gain 1 s^d) :=
  ((Bound.const (tariff_nonneg ..)).mul (((Bound.const zero_le_one).add
    (Bound.radius B)).pow _)).mul ((Bound.rate 1).pow _)

variable [Nonempty A]

set_option maxHeartbeats 1800000 in
theorem Reach.read (hw : Frame l L R S q hκ hc hν η)
    {U : Jet.Panel A X S}
    (g : Tame l R q (following q) U)
    (h : Reach (width m) l L R (following q) V)
    (hr : Strong l R (fun s => 2*R s) (following q) V)
    (d : ℕ) :
    Reach (width m) l L R q
      (fun s x i => reading hc (positive (hw.lower s i) hκ) d (U s x i).1 (V s x i)) := by
  intro B δ
  obtain ⟨j,a,_,he⟩ := rough hw hr
  obtain ⟨ε,hε⟩ := (budget m d (B+1)).discount (δ-1)
  obtain ⟨k,c,hk,h⟩ := h (B+1) ε
  let K₀ := max k j
  have hk' : 2 ≤ K₀ := hk.trans (le_max_left ..)
  have hi := (input_two d (by omega : 0 < K₀)).trans (input_le _ _)
  obtain ⟨e,he',hg⟩ := field hw g (input d K₀) hi
  refine ⟨input d K₀,c+1,hi,fun D => ?_⟩
  let J := max (B+1) (width m*D+1)
  filter_upwards [h D,he D,hg D 1 one_pos,hw.step,hw.time D,same hw J,
    error hw d K₀ a J D hk' he' (δ-1),hw.top.eventually hε,
    hw.top.eventually (gain_later 3 (sub_lt_self δ one_pos)),
    hw.top.eventually_ge_atTop 1,hw.top.eventually (stretch (width m) B D),
    hw.top.eventually (margin d B),hw.top.eventually (square B)]
    with s hs hR hH hs' ht hS herr hb hsum hL ht' hm hsq x hx i hi' t htime
  have hv₀ := htime.1
  rw [Nat.add_mul,one_mul] at hv₀
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have htop : t ≤ D*L s := by have := htime.2; omega
  have hf := (hs x hx i hi' t ⟨by omega,htop⟩).mono (le_max_left k j) le_rfl le_rfl le_rfl
  have h₀ := (hs' i (ht i hi')).1
  have hh := hH _ hx i hi'
  have hp : Update.Dual.Priced (q s (i+1)) K₀ a (gain 1 (L s)) (V s x i) := by
    intro N hN f
    exact (hR x hx _ hi' N hN f).trans (mul_le_mul_of_nonneg_left
      (normAt_mono _ (le_max_right k j) f) (mul_nonneg (Offset.gain_pos ..).le (by positivity)))
  intro n hn v hv
  rw [pow_succ',mul_smul]
  intro hV hzero f T htest
  let M := limit (B+1) (L s)
  obtain ⟨hn',hmargin⟩ := hm n hn M le_rfl
  have hMJ : M ≤ limit J (L s) := limit_mono (le_max_left ..) _
  have hv' := box_subset (limit_mono (le_max_right (B+1) (width m*D+1)) _) (ht' t htop v hv)
  have hu := move_inside hv' (by omega : limit J (L s)+M ≤ S s)
  have hz := Drift.center (by omega : M ≤ S s)
  have hq := positive (hw.lower s i) hκ
  have hz' := positive (hw.lower s (i+1)) hκ
  have h₃ := herr i hi' (V s x i) (U s x i).1 hp hh hv' ⟨hsq,hMJ⟩ hmargin hn' hV hu f htest
  have h₄ := herr i hi' (V s x i) (U s x i).1 hp hh (origin _) ⟨hsq,hMJ⟩ hmargin hn' (by rwa [smul_zero]) hz f htest
  simp only [smul_zero] at h₄
  have h₅ := Update.Ring.posterior_price hc hq hz' h₀.homogeneous h₀.push (by omega : 0 < K₀)
    he' (Offset.gain_pos ..) hh hn' f
  have h₆ := hf M le_rfl v (box_subset (Nat.le_succ B) hv) hu hz _
    (h₅.trans (mul_le_mul (rough_bound m d M (Offset.gain_pos ..)) htest (normAt_nonneg ..)
      ((Update.Ring.rough_nonneg m d M (Offset.gain_pos ..)).trans (rough_bound m d M (Offset.gain_pos ..)))))
  have hT := (normAt_nonneg ..).trans htest
  refine le_trans (Drift.three h₃ h₄ (h₆.trans ?_)) ?_
  · exact le_trans (le_of_eq (by unfold M; ring)) (mul_le_mul_of_nonneg_right hb hT)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hsum hT

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple
end
