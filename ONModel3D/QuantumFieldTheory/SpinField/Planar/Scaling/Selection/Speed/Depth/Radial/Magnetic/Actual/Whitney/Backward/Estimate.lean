module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Backward.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Backward.Accuracy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Backward.Control
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Bound the complete reverse residual on both sides. Keep the last insertion separate while upgrading bounded tests to the dual moment estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Backward

open Filter Finset Reference MeasureTheory
open Meet (PositiveScale window)
open Meet.Reading (positive Hilbert)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays advance)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects average Route)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Adjacent ValidStep)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Relative (variation)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Update (Layers Invariant)
open Residual (slice after Rep)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
local notation "Time" => ℕ × ℤ

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A} {r : Route A (Word A m)}
    {μ : Schedule} {ν : ProbabilityMeasure Ω} {hc : Meet.Mixing.Interior K}
    {κ δ η ε : ℝ} {hκ : 0 < κ} {l : Filter ℕ} {y : ℕ → ℝ} {S : ℕ → ℕ}
    {p q : Time → Letters A} {hp : ∀ i, Lower (p i) κ} {hq : ∀ i, Lower (q i) κ}
    {hh : ∀ i, Homogeneous (q i)} {V : Time → Layers A} {N : ℕ} {D : Detector A X}
    {hN : D.sites ⊆ box N} {hs : ∀ s, N ≤ S s}

open Residual (scale_slice on_slice time_limit absorb_nat)
open Reverse (Cost)

variable {H : Time → Layers A} {F : ∀ s : Time, Reverse.Row A (S s.1)}
    {T : ∀ s : Time, Update.Power.Pair A (S s.1)} {k j n : ℕ} {B : ℝ}

open Actual.Stream (Data Match Ready)
open Actual.Overlap (Setting Trial Uniform)
variable {hhp : ∀ i, Homogeneous (p i)} {P : Time → Layers A}
    {G Gp : ∀ s : Time, Reverse.Row A (S s.1)}
    {Tp : ∀ s : Time, Update.Power.Pair A (S s.1)}

open Chain.Scale.Report.Gain.Carrier.Balance (PosteriorExpansion display Moment)
open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)
open Chain.Scale.Report.Gain.Carrier (sharpen)
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Update.Clip (order reach)
open Critical.Cut (box_subset)
open Meet.Taylor (table)

variable {I : Type} {t : Filter I} {σ : I → Time} {s R : I → ℕ}
    {e b : ℝ} {d L J M u : ℕ} {A₀ U : Time → Layers A}

variable (h : Stream.Data ν δ hc β r μ hκ l y hp hq hh V D hN hs)

open Residual (subinterval next_slice)
open Update.Clip (length gap)
open Actual.Update.Dual (reading Priced)
open Update.Ring (Physical Step)
open Actual.Stream (Choice pair terms)
open Actual.Overlap (excess)
open Actual.Whitney.Dual (moved)

variable (g : Trial hc β hκ l y hp hhp S P Gp Tp j)
    {a c w M₀ J₀ i : ℕ}

def last (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hp : ∀ i, Lower (p i) κ)
    (S : ℕ → ℕ) (j : ℕ) (P : Time → Layers A)
    (F : ∀ i : Time, Reverse.Row A (S i.1)) (i : Time) :=
  reading (s := S i.1) hc (positive (hp i) hκ) (length j) (P i) (F (after i))

omit [Nonempty A] in
theorem split (hc : Meet.Mixing.Interior K) (hκ : 0 < κ)
    (hp : ∀ i, Lower (p i) κ) (S : ℕ → ℕ)
    (P : Time → Layers A) (F : ∀ i : Time, Reverse.Row A (S i.1))
    (i : Time) (ht : K.push (p i) = p (after i)) (j : ℕ) :
    excess hc hκ hp S j P F i = error hc hκ hp S j P F i + last hc hκ hp S j P F i :=
  Stream.gap_eq hc hκ hp P F i ht j

theorem final_bound (v : Setting ν δ hc β l y p S)
    (hr : Physical ν η) (hδ : δ ≤ η) (hB : 0 < B)
    (hk : 2 ≤ k) (hF : Rows l y p S F k) (he : 0 < e)
    (hP : ∀ᶠ i in slice l y B, Decays (p i) (order (length j) k) e (y i.1) (P i)) :
    ∃ a : ℕ, ∀ᶠ i in slice l y B, Cost (p i) (order (length j) k) a (y i.1^j)
      (last hc hκ hp S j P F i) := by
  obtain ⟨a,ha⟩ := hF B hB
  obtain ⟨C,hC,ht⟩ := Update.Clip.last hr m (Stream.orders j) k a (by omega) he one_pos
  rw [Stream.length_eq] at ht
  have hy := scale_slice v.positive B
  refine ⟨a+3*length j,?_⟩
  filter_upwards [ha,v.step hδ B hB,hP,hy.pos,absorb_nat hy
    (by unfold length; omega : j < length j) C] with i hi hv hp₀ hy' hu
  exact (ht hc (positive (hp i) hκ) (positive (hp (after i)) hκ) hy' hv.1 hp₀ hi.2).mono
    (by positivity) le_rfl le_rfl hu

include g in
theorem original (hB : 0 < B) :
    ∃ k a : ℕ, ∀ᶠ i in slice l y B, Cost (p i) k a (y i.1^(j-1))
      (excess hc hκ hp S j P Gp i) := by
  obtain ⟨k,_,h₀⟩ := g.high
  obtain ⟨a,ha⟩ := (h₀ B hB).row
  refine ⟨k,a,?_⟩
  filter_upwards [ha,g.row B hB] with i hi hr
  rw [excess,hr,← neg_sub,← neg_one_smul ℝ]
  simpa only [abs_neg,abs_one,one_mul,Prod.snd_sub] using Update.Clip.scale_cost hi (-1)

include g in
theorem origin (v : Setting ν δ hc β l y p S)
    (hr : Physical ν η) (hδ : δ ≤ η) (hk : 2 ≤ k) (hF : Rows l y p S Gp k)
    (hB : 0 < B) (hj : M+2 ≤ j) :
    ∃ w a : ℕ, ∀ᶠ i in slice l y B, Cost (p i) w a (y i.1^M)
      (error hc hκ hp S j P Gp i) := by
  have hy := scale_slice v.positive B
  obtain ⟨_,_,h₀⟩ := g.small
  have ho : 2 ≤ order (length j) k := hk.trans (le_max_left ..)
  obtain ⟨e,he,hi⟩ := (h₀ B hB).field (order (length j) k) ho
  have hP : ∀ᶠ i in slice l y B, Decays (p i) (order (length j) k) e (y i.1) (P i) := by
    filter_upwards [hi,hy.pos,hy.zero.eventually_le_const one_pos] with i hu hp' hv
    exact hu.mono le_rfl le_rfl (pow_le_of_le_one hp'.le hv (by decide))
  obtain ⟨a,ha⟩ := final_bound (hκ := hκ) (hp := hp) v hr hδ hB hk hF he hP
  obtain ⟨w,b,hb⟩ := original g hB
  refine ⟨max w (order (length j) k),max b a,?_⟩
  filter_upwards [ha,hb,v.step hδ B hB,hy.pos,hy.zero.eventually_le_const one_pos,
    absorb_nat hy (by omega : M < j-1) 2] with i ha hb hv hi hu ht
  rw [split hc hκ hp S P Gp i hv.1.push j] at hb
  have hc' := Stream.subtract (hb.mono (by positivity) (le_max_left ..) (le_max_left ..) le_rfl)
    (ha.mono (by positivity) (le_max_right ..) (le_max_right ..) le_rfl)
  rw [add_sub_cancel_right] at hc'
  exact hc'.mono (by positivity) le_rfl le_rfl
    (by linarith only [ht,pow_le_pow_of_le_one hi.le hu (Nat.sub_le j 1)])

theorem estimate (v : Setting ν δ hc β l y p S)
    (hr : Physical ν η) (hδ : δ ≤ η) (hB : 0 < B)
    (hk : 2 ≤ k) (hF : Rows l y p S F k) (he : 0 < e)
    (hP : ∀ᶠ i in slice l y B, Decays (p i) (order (length j) k) e (y i.1) (P i))
    (hκ : 0 < κ) (hp : ∀ i, Lower (p i) κ) :
    ∃ a : ℕ, ∃ C > (0:ℝ), ∀ᶠ i in slice l y B,
      Cost (p i) (order (length j) k) a C (error hc hκ hp S j P F i) := by
  obtain ⟨a,ha⟩ := hF.price hB hk hκ hp
  obtain ⟨_,_,C,hC,_,hu⟩ := Update.Clip.outer hr m (length j) k a (by omega) he two_pos
  refine ⟨a+3*length j,C,hC,?_⟩
  filter_upwards [ha,v.step hδ B hB,hP,(scale_slice v.positive B).zero.eventually_le_const one_pos]
    with i hi hv hh hc'
  exact (hu hc (positive (hp i) hκ) (positive (hp (after i)) hκ) hv.1
    (hh.mono le_rfl le_rfl hc') hi.1 hi.2.1 hi.2.2).1

theorem upgrade (v : Setting ν δ hc β l y p S)
    (hr : Physical ν η) (hδ : δ ≤ η) (hB : 0 < B)
    (hk : 2 ≤ k) (hF : Rows l y p S F k) (he : 0 < e)
    (hP : ∀ᶠ i in slice l y B, Decays (p i) (order (length j) k) e (y i.1) (P i))
    (hh : Scope.Checks (scale_slice v.positive B) (fun i => S i.1)
      (fun i => (2:ℝ) • error hc hκ hp S j P F i) (2*(n+3+1)+1)) (hj : n+4 ≤ j) :
    ∃ a : ℕ, ∀ᶠ i in slice l y B,
      Cost (p i) (2*order (length j) k) a (y i.1^(n+3)) (excess hc hκ hp S j P F i) := by
  have hy := scale_slice v.positive B
  obtain ⟨a,C,hC,ha⟩ := estimate v hr hδ hB hk hF he hP hκ hp
  have ho : 2 ≤ order (length j) k := hk.trans (le_max_left ..)
  have h₂ : ∀ᶠ i in slice l y B, Cost (p i) (order (length j) k) a (|2| * C)
      ((2:ℝ) • error hc hκ hp S j P F i) := ha.mono fun _ h => Update.Clip.scale_cost h 2
  obtain ⟨u,hG⟩ := Scope.upgrade hy (fun i => positive (hp i) hκ) (by omega)
    (by positivity : 0 ≤ |(2:ℝ)| * C) h₂ hh
  obtain ⟨b,hL⟩ := final_bound (hκ := hκ) (hp := hp) v hr hδ hB hk hF he hP
  refine ⟨max u b,?_⟩
  filter_upwards [v.step hδ B hB,hG,hL,hy.pos,absorb_nat hy
    (by omega : n+3 < j) 2] with i hv hu hl hi ht
  rw [split hc hκ hp S P F i hv.1.push j]
  have h₀ := Update.Clip.scale_cost hu (1/2)
  rw [smul_smul,show (1:ℝ)/2*2=1 by norm_num,one_smul,
    abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at h₀
  have h₁ := h₀.mono (by positivity) le_rfl (le_max_left u b) le_rfl
  have h₃ := hl.mono (by positivity) (Nat.le_mul_of_pos_left _ two_pos)
    (le_max_right u b) le_rfl
  exact (h₁.add h₃).mono (by positivity) le_rfl le_rfl (by linarith only [ht])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Backward
end
