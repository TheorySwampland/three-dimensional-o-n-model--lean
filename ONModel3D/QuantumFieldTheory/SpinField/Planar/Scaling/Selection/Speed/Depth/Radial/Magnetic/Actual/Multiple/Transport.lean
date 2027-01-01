module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple.End
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple.Link
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple.Reach
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Deduce control at all sufficiently large lattice multiples
from the corresponding property of the forcing rows. The last
steps are reserved for the forcing, so their required length
is chosen before the temporal contraction length. -/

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

open Reverse (band band_apply lift_lift lift_self normAt_lift normAt_sub predict_contract along)
open Finset
variable [Nonempty A] {e : ℝ} {L₀ t₀ : ℕ}

open Actual.Drift (Change)
variable {F₀ W₀ : ℕ → Reverse.Row A N} {c ω P₀ : ℝ}
local notation "b₀" => width m
local notation "J₀" => wide (width m) B D
local notation "M₀" => limit (B+1) o
local notation "P₁" => limit (wide (width m) B D) o


theorem advance {o R i u D : ℕ} (hi : Near D o R i) (hu : u ≤ D*o) :
    Near (2*D) o R (i+u) := by
  unfold Near at *
  rw [mul_assoc]
  omega

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 4096 in
theorem transport (hw : Supply l L R S q hκ hc hν η)
    (hg : Strong l R (fun s => 2*R s+1) q V)
    (g : Reach (width m) l L R q W)
    (he : ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 → ∀ i < 2*R s, ∀ f, V s x i f =
      W s x i f + V s x (i+1) (Reverse.predict hc hκ (hw.lower s) (S s) i f)) :
    Reach (width m) l L R q V := by
  obtain ⟨_,hv⟩ := Offset.strip hw.toFrame (fun _ => Nat.le_succ _) hg
  obtain ⟨k,a,hk,hv⟩ := hv 0
  obtain ⟨e,he₀,he₁,hin⟩ := hw.windows
  obtain ⟨C,hC,c,hc',hband⟩ := band_error (K := K) (L₀ := (Reverse.charge hν).choose_spec.2.choose)
    hν hk
  intro B δ
  obtain ⟨j,u,hj,hg⟩ := g (B+1) (δ-3)
  obtain ⟨A₀,hA⟩ := endpoint (A := A) hν m a B u hk δ
  have hneed : 2*k ≤ need k j := (le_max_left ..).trans (le_max_left ..)
  refine ⟨need k j,A₀+u,by omega,fun D => ?_⟩
  let J := wide (width m) B D
  filter_upwards [he,hw.step,hw.toFrame.time (2*D),hin,chart hw.toFrame (width m) B D,
    hg (2*D),hv (2*D) 1 one_pos,predict hw.toFrame k a B D hk (δ-3),
    hw.top.eventually (transition a B J hC hc' δ),hw.top.eventually (hA D),
    hw.top.eventually (sum_cost D δ)]
    with s he hs ht hin hz hg hv hp hcost hA hsum x hx i hi t htime
  let o := L s
  let r := t-u*o
  have h₀ := htime.1
  rw [add_mul] at h₀
  have h₁ : r ≤ t := Nat.sub_le ..
  have h₂ : A₀*o ≤ r := by unfold r o; omega
  have h₃ : t-r ≤ u*o := by unfold r; omega
  have h₄ (j : ℕ) (hj : j ≤ r) := advance hi ((hj.trans h₁).trans htime.2)
  have h₅ (j : ℕ) (hj : j ≤ r) := ht _ (h₄ j hj)
  have ht₀ := (hin i r (h₅ _ le_rfl).le).initial
  have ht₁ (j : ℕ) (hj : j < r) := (hs _ (h₅ j hj.le)).1.push
  have h₆ (j : ℕ) (hj : j ≤ r) : Update.Dual.Priced (q s (i+j)) k a
      (gain 1 o) (V s x (i+j)) :=
    (hv x hx _ (h₄ j hj)).priced (by omega)
  intro n hn v hv h' h'' f T hf
  have h₇ : 2*n ≤ limit (B+1) o := (Nat.mul_le_mul_left 2 hn).trans hz.radius
  have hM : limit (B+1) o ≤ limit J o := le_trans (Nat.le_add_right _ 34) hz.span
  have hm : n ≤ limit (B+1) o := by omega
  have hP := hm.trans hM
  have hnorm := (normAt_mono _ hneed f).trans hf
  have hT := (normAt_nonneg ..).trans hf
  let d := Multiple.path hc hκ (hw.lower s) hz hv htime.2 hP f i (V s x)
  have hEnd : |d r| ≤ gain (δ-1) o*T :=
    (hA (Y := V s x) hc hκ (hw.lower s) hz hv htime.2 hP f hw.outside hw.interior
      he₀ ht₀ ht₁ hn (hw.homogeneous s (i+r)) h₂ h₁ h₃ (h₆ r le_rfl)).trans
      (mul_le_mul_of_nonneg_left hnorm (Offset.gain_pos ..).le)
  have hLink : ∀ j < r, |d j-d (j+1)| ≤ gain (δ-2) o*T := by
    refine link hc hκ (hw.lower s) (hw.homogeneous s) hz hv htime.2 hM hm f i (V s x)
      (W s x) hk hj hf h₆ ht₁ (fun j hj => he x hx _ (h₅ j hj.le)) ?_ ?_ ?_ hcost h₁
    · intro j hj
      have hu : u*o ≤ t-j := by unfold r at hj; omega
      have hb := (Nat.sub_le t j).trans htime.2
      exact hg x hx _ (h₄ j hj.le) _ ⟨hu,hb.trans (Nat.mul_le_mul_right _ (by omega))⟩
    · intro j hj
      have hle := ((hj.le.trans h₁).trans htime.2).trans hz.ample
      have hb := hband hc hκ (fun j => hw.lower s (i+j)) hm hM he₁ ht₀ ht₁ hj.le h₇ hle hz.depth f
      refine hb.trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hnorm (by positivity)
    intro j hj g hG
    exact hp _ (h₄ j hj.le) _ (h₆ (j+1) hj) hM _ hG
  rw [← first hc hκ (hw.lower s) hz hv htime.2 hP f i (V s x) h' h'']
  refine (finish hLink).trans ((add_le_add hEnd le_rfl).trans ?_)
  rw [← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right (hsum r (h₁.trans htime.2)) hT

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple
end
