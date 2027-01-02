module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Backward.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Change.Apply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Mount.Representative
import Mathlib.Tactic.Positivity

/-! Move the reverse update through the actual base law using common bounded tests. Fix the dual moment before choosing the comparison representative. -/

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
open Scope (Panel)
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
open NonGaussian

def Predicted (hc : Meet.Mixing.Interior K) (hκ : 0 < κ)
    (hp : ∀ i, Lower (p i) κ) (hq : ∀ i, Lower (q i) κ)
    (P H : Time → Layers A) (i : Time) (d k n : ℕ) (D : ℝ) {s N : ℕ} (h : s ≤ N) : Prop :=
  ∀ (hr : n ≤ s) (f : Reverse.Test A n), (∀ x, |f x| ≤ 1) →
    Common.Holds (positive (hp (after i)) hκ) (positive (hq (after i)) hκ)
      h k (Finite.limit d) D
      (prediction hc (positive (hp i) hκ) (P i) d hr f)
      (prediction hc (positive (hq i) hκ) (H i) d hr f)

include h in
set_option maxHeartbeats 750000 in
theorem predict
    (ht : Change.Transfer hc hκ hp hq hh l y B V d k M J₀)
    (hJ : J₀ ≤ J) (he : 0 < e) (hb : 0 < b)
    (hA : Change.base l y B hh V A₀ J e b u)
    (hP : ∀ᶠ i in slice l y B, Decays (p i) (2*J) e (y i.1^5) (P i)) :
    let a := fun i : Time => y i.1
    let hy := scale_slice h.positive B
    let s := size a d
    ∃ R : Time × ℕ → ℕ, ∃ hu : ∀ i, s i ≤ R i,
      Panel (Scope.tests hy) (a ∘ Prod.fst) R ∧
      ∀ᶠ i in Scope.tests hy, R i ≤ S i.1.1 ∧
        Predicted hc hκ hp hq P (A₀+layer p q P) i.1 d k i.2 (a i.1^M) (hu i) := by
  intro a hy s
  obtain ⟨L,hL,ht⟩ := ht
  have hs := panel hy d
  let R (i : Time × ℕ) := L*combine (s i) m
  have hr : Panel (Scope.tests hy) (a ∘ Prod.fst) R :=
    ((hs.combined (Scope.positive hy) m).multiple (Scope.positive hy) hL)
  have h₀ := Scope.visit hy
  have h₁ := inside hy (R := fun i => S i.1)
    ((time_limit l y B).eventually (h.panel 1 one_pos)) hr
  refine ⟨R,fun i => Change.room hL m (s i),hr,?_⟩
  filter_upwards [h₁,ht hJ he hb hA h₀ hs,h₀.eventually hP,h₀.eventually hy.pos]
    with i h₁ h₂ h₃ hi
  exact ⟨h₁,fun h f hf =>
    Change.Available.cylinder (hκ := hκ) (hp := hp) (hq := hq) (f := f)
      (h₂ (room a d i).2 h₃).1 hi.le h hf⟩

include h g in
set_option maxHeartbeats 1650000 in
set_option maxRecDepth 4096 in
theorem check (v : Setting ν δ hc β l y p S)
    (hr : Physical ν η) (hδ : δ ≤ η) (hB : 0 < B)
    (hk : 2 ≤ k) (hp₀ : Rows l y p S Gp k)
    (hq₀ : Rows l y q S (moved hκ hq p S Gp) k)
    (hj : M+3 ≤ j)
    (ht : Change.Transfer hc hκ hp hq hh l y B V (length j) k (M+1) J₀)
    (hJ : J₀ ≤ J) (he : 0 < e) (hb : 0 < b)
    (hA : Change.base l y B hh V A₀ J e b u)
    (hP : ∀ᶠ i in slice l y B, Decays (p i) (2*J) e (y i.1^5) (P i))
    (hd : 0 < ε)
    (hP' : ∀ᶠ i in slice l y B, Decays (p i) (order (length j) k) ε 1 (P i))
    (hV' : ∀ᶠ i in slice l y B, Decays (q i) (order (length j) k) ε 1 ((A₀+layer p q P) i)) :
    Scope.Checks (scale_slice h.positive B) (fun i => S i.1)
      (fun i => (2:ℝ) • error hc hκ hq S j (A₀+layer p q P) (moved hκ hq p S Gp) i) M := by
  have hy := scale_slice h.positive B
  have htest := Scope.positive hy
  have hvisit := Scope.visit hy
  obtain ⟨a₁,h₁⟩ := hp₀.price hB hk hκ hp
  obtain ⟨a₂,h₂⟩ := hq₀.price hB hk hκ hq
  obtain ⟨a₃,h₃⟩ := accuracy h g (M+1) hB
  obtain ⟨w,a₄,h₄⟩ := origin g v hr hδ hk hp₀ hB (by omega : M+1+2 ≤ j)
  obtain ⟨R,hu,hR,h₅⟩ := predict h ht hJ he hb hA hP
  let a := max a₁ a₂
  have hs' := panel hy (length j)
  have h₆ := control (A := A) hr htest hs' m (length j) k a (M+1) (by omega) hd
  have h₇ := absorb htest (R := Prod.snd) (Scope.slow hy) hR a a₃ a₄ M (Finite.limit (length j))
  have hC := zero_lt_one.trans_le (Finite.limit_one (length j))
  filter_upwards [hvisit.eventually h₁,hvisit.eventually h₂,hvisit.eventually h₃,
    hvisit.eventually h₄,h₅,h₆,h₇,hvisit.eventually hP',hvisit.eventually hV',
    hvisit.eventually (v.step hδ B hB),hvisit.eventually (h.step hδ B hB),htest.pos]
    with i hp₁ hq₁ h₃ h₄ h₅ h₆ h₇ hP' hV' hv hh' hi hn f hf
  have hr₁ := Update.Clip.raise hp₁.2.1 zero_le_two le_rfl (le_max_left a₁ a₂) le_rfl
  have hr₂ := Update.Clip.raise hq₁.2.1 zero_le_two le_rfl (le_max_right a₁ a₂) le_rfl
  have hr₀ := room (fun i : Time => y i.1) (length j) i
  have hh₀ := match_gap (hu i) h₅.1 hr₀.1 hr₀.2 (by omega) hC
    (pow_nonneg hi.le _) hr₁ hr₂ h₃.1 h₃.2
    (h₆ hc _ (positive (hp (after i.1)) hκ) hv.1 hP' hr₁) (h₆ hc _ (positive (hq (after i.1)) hκ) hh'.1 hV' hr₂) h₄ hf (h₅.2 _ f hf)
  rw [LinearMap.smul_apply,smul_eq_mul,abs_mul,abs_of_pos two_pos]
  exact (mul_le_mul_of_nonneg_left hh₀ zero_le_two).trans h₇

include h g in
set_option maxHeartbeats 1750000 in
set_option maxRecDepth 4096 in
theorem backward (hν : IsFreeBoundaryState betaChi ν) (hδ : δ ≤ (display hν).choose)
    (v : Setting ν δ hc β l y p S) (u₀ : Setting ν δ hc β l y q S)
    (hr : Overlap.Uniform ν δ) (hk : 2 ≤ k) (hp₀ : Rows l y p S Gp k)
    (hq₀ : Rows l y q S (moved hκ hq p S Gp) k)
    (hB : 0 < B) (hj : 2*n+12 ≤ j) :
    ∃ J₀ : ℕ, ∀ {J}, J₀ ≤ J → ∀ {e e' b : ℝ} {u : ℕ} {H A₀ : Time → Layers A},
      0 < e → 0 < e' → 0 < b → Change.base l y B hh V A₀ J e b u →
      A₀+layer p q P = H →
      (∀ᶠ i in slice l y B, Decays (q i) (2*J) e' (y i.1) (H i)) →
    ∃ a : ℕ, ∀ᶠ i in slice l y B, Cost (q i) (2*order (length j) k) a (y i.1^(n+3))
      (excess hc hκ hq S j H (moved hκ hq p S Gp) i) := by
  let M := 2*(n+3+1)+1
  obtain ⟨J₁,hJ₁,ht⟩ := Change.transfer h hν hδ v hr hB
    (by unfold length M; omega : 2*(M+1+1) ≤ length j) hk
  let w := order (length j) k
  refine ⟨max J₁ w,?_⟩
  intro J hJ e e' b u H A₀ he he' hb hA hEq hH
  subst H
  obtain ⟨η,_,_,_,hη,_,_,_,h₀,_⟩ := hr.resource
  have hJ' := (le_max_left ..).trans hJ
  have hj' := (le_max_right ..).trans hJ
  have hw : w ≤ 2*J := hj'.trans (Nat.le_mul_of_pos_left J two_pos)
  obtain ⟨_,_,hP⟩ := g.small
  obtain ⟨c,hc',hP₀⟩ := (hP B hB).field (2*J) (by omega)
  have hy := scale_slice h.positive B
  have hP' : ∀ᶠ i in slice l y B, Decays (p i) (2*J) (min e c) (y i.1^5) (P i) := by
    filter_upwards [hP₀,hy.pos,hy.zero.eventually_le_const one_pos] with i hu hi hv
    exact hu.mono le_rfl (min_le_right ..) (pow_le_pow_of_le_one hi.le hv (by decide : 5 ≤ 7))
  have hm : Change.base l y B hh V A₀ J (min e c) b u :=
    hA.mono fun i hi => ⟨hi.1.mono le_rfl (min_le_left ..) le_rfl,hi.2⟩
  refine upgrade u₀ h₀ hη hB hk hq₀ he' (hH.mono fun _ hi =>
    hi.mono hw le_rfl le_rfl) ?_ (by omega)
  refine check h g v h₀ hη hB hk hp₀ hq₀ (by unfold M; omega : M+3 ≤ j)
    ht hJ' (lt_min he hc') hb hm hP' (lt_min (lt_min he hc') he') ?_ ?_
  · filter_upwards [hP',hy.pos,hy.zero.eventually_le_const one_pos] with i hu hi hv
    exact hu.mono hw (min_le_left ..) (pow_le_one₀ hi.le hv)
  filter_upwards [hH,hy.zero.eventually_le_const one_pos] with i hu hi
  exact hu.mono hw (min_le_right ..) hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Backward
end
