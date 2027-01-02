module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Exact.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Exact.Normalized
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pay for each positive marked term using the background congruence and the current size of the actual field difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Exact

open Selection.Speed.Depth.Radial.Magnetic.Actual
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
open scoped Classical RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2
local notation "Time" => ℕ × ℤ

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A} {r : Route A (Word A m)}
    {μ : Schedule} {ν : ProbabilityMeasure Ω} {hc : Meet.Mixing.Interior K}
    {κ δ η ε : ℝ} {hκ : 0 < κ} {l : Filter ℕ} {y : ℕ → ℝ} {S : ℕ → ℕ}
    {p q : Time → Letters A} {hq : ∀ i, Lower (q i) κ}
    {hh : ∀ i, Homogeneous (q i)} {V : Time → Layers A} {N : ℕ} {D : Detector A X}
    {hN : D.sites ⊆ box N} {hs : ∀ s, N ≤ S s}

open Residual (scale_slice on_slice time_limit absorb_nat)
open Reverse (Cost)

variable {H : Time → Layers A} {F : ∀ s : Time, Reverse.Row A (S s.1)}
    {T : ∀ s : Time, Update.Power.Pair A (S s.1)} {k j n : ℕ} {B : ℝ}

open Meet (depth)
open Actual.Stream (dual)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Spans Step Start Inputs)
open Residual (reach_pos)
open scoped Topology

variable {g : Filter ℕ} {Z : ℕ → Letters A} {L : ℕ} {a t : ℕ → ℕ}
    {G : ∀ s : Time, Reverse.Row A (S s.1)} {U : Time → Layers A}
    {b c d e : ℝ} {u v f M : ℕ}

open Actual.Overlap (Setting Stable)
open Actual.Update (average)
open Actual.Update.Dual (reading reading_apply)
open Actual.Update.Clip (order scale_cost)
open Actual.Update.Ring (input)
open Actual.Polynomial (charge)
open Chain.Scale.Report.Gain.Carrier.Tier (zero_decays)
open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)

open Actual.Physical (Centered)
open Actual.Stream (fieldError scaled)
open Chain.Scale.Report.Gain.Carrier (summed_scale)
open Chain.Scale.Report.Gain.Carrier.Tier (constant_shifts)

open Chain.Scale.Report.Gain.Carrier.Tier (decays_sub)
open Actual.Update.Power (secantCost_nonneg)
variable {W : Time → Layers A} {N₀ : ℕ}

def Paired (l : Filter ℕ) (y : ℕ → ℝ) (hh : ∀ s, Homogeneous (q s)) (j : ℕ)
    (H W : Time → Layers A) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ B > (0:ℝ), ∃ d > (0:ℝ), ∃ b > (0:ℝ), ∃ u : ℕ,
    ∀ᶠ s in slice l y B, Rep (hh s) k d (y s.1^j) b (y s.1^(-(u:ℝ)))
      (summed (q s) (H s) - summed (q s) (W s))

def term (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ s, Lower (q s) κ)
    (H U : Time → Layers A) (i : ℕ) (s : Time) : Hilbert (q (after s)) :=
  summed (q (after s)) (forward hc (positive (hq s) hκ) (q (after s)) (i+1) (H s) (U s))

def total (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ s, Lower (q s) κ)
    (H U : Time → Layers A) (N : ℕ) (s : Time) : Hilbert (q (after s)) :=
  ∑ i ∈ range N, term hc hκ hq H U i s

variable (h : Setting ν δ hc β l y q S) (hr : Stable ν δ) (hp : Screen ν δ)
    (hH : Local l y q 6 H) (hW : Local l y q 6 W)
    (hU : Local l y q 0 U) (hV : Local l y q 0 V)
    (hΔ : Local l y q n (U-V)) (hP : Paired l y hh j H W) (hj : n+6 ≤ j)

include h hr hp hH hW hU hV hΔ hP hj

set_option maxHeartbeats 1500000 in
theorem component (i : ℕ) (hk : 2 ≤ k) (hB : 0 < B) :
    ∃ c > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ᶠ s in slice l y B,
      Source.Bound (q (after s)) k c (C*y s.1^(n+6))
        (term hc hκ hq H U i s - term hc hκ hq W V i s) := by
  have ht := demand_two (i+1) k
  obtain ⟨a,ha,h₁⟩ := hH _ ht B hB
  obtain ⟨b,hb,h₂⟩ := hW _ ht B hB
  obtain ⟨c,hc',h₃⟩ := hU _ ht B hB
  obtain ⟨d,hd,h₄⟩ := hV _ ht B hB
  obtain ⟨e,he,h₅⟩ := hΔ _ ht B hB
  obtain ⟨g,hg,r,hr',u,h₆⟩ := hP _ ht B hB
  have hδ := lt_min (lt_min ha hb) (lt_min (lt_min hc' hd) (lt_min he hg))
  obtain ⟨f,hf,C,hC,h₇⟩ := estimates hp m (i+1) (2*k) (by omega) hδ
  have hv : 0 ≤ factor (i+1) C := mul_nonneg (secantCost_nonneg _) (by positivity)
  have hy := scale_slice h.positive B
  refine ⟨f,hf,C+factor (i+1) C,by positivity,?_⟩
  filter_upwards [h₁,h₂,h₃,h₄,h₅,h₆,h.step le_rfl B hB,hy.pos,hy.zero.eventually_le_const one_pos]
    with s h₁ h₂ h₃ h₄ h₅ h₆ hs hp' hl
  rw [pow_zero] at h₃ h₄
  have h₈ : Estimate hc (positive (hq s) hκ) (q (after s)) (i+1) (2*k) _ f C :=
    h₇ hc _ (positive (hq (after s)) hκ) hs.1
  rw [Nat.add_comm n,pow_add,← mul_assoc]
  refine compare hr hp hs.1 (positive (hq s) hκ) (positive (hq (after s)) hκ) (by omega : 1 ≤ k) (Nat.succ_pos i) hδ hf hC h₈
    (pow_pos hp' 6) (pow_le_one₀ hp'.le hl) (pow_pos hp' n) (pow_le_one₀ hp'.le hl)
    (h₁.mono le_rfl (min_le_of_left_le (min_le_left ..)) le_rfl)
    (h₂.mono le_rfl (min_le_of_left_le (min_le_right ..)) le_rfl)
    (h₃.mono le_rfl (min_le_of_right_le (min_le_of_left_le (min_le_left ..))) le_rfl)
    (h₄.mono le_rfl (min_le_of_right_le (min_le_of_left_le (min_le_right ..))) le_rfl)
    (h₅.mono le_rfl (min_le_of_right_le (min_le_of_right_le (min_le_left ..))) le_rfl)
    hr' (B := y s.1^(-(u:ℝ))) ?_
  refine h₆.mono le_rfl (min_le_of_right_le (min_le_of_right_le (min_le_right ..))) ?_
    le_rfl le_rfl
  rw [← pow_add,Nat.add_comm]
  exact pow_le_pow_of_le_one hp'.le hl hj

theorem all_terms (N : ℕ) (hk : 2 ≤ k) (hB : 0 < B) :
    ∃ c > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ᶠ s in slice l y B,
      Source.Bound (q (after s)) k c (C*y s.1^(n+6))
        (total hc hκ hq H U N s - total hc hκ hq W V N s) := by
  induction N with
  | zero =>
    refine ⟨1,one_pos,0,le_rfl,.of_forall fun s => ?_⟩
    simp only [total,range_zero,sum_empty,sub_self,zero_mul]
    refine ⟨0,zero_decays (by omega),?_⟩
    simpa only [zero_smul] using summed_scale (p := q (after s)) 0 0
  | succ N ih =>
    obtain ⟨c,hc',C,hC,ht⟩ := ih
    obtain ⟨b,hb,D,hD,hu⟩ := component (hκ := hκ) (hq := hq) h hr hp hH hW hU hV hΔ hP hj N hk hB
    refine ⟨min c b,lt_min hc' hb,C+D,add_nonneg hC hD,?_⟩
    filter_upwards [ht,hu] with s ht hu
    rw [total,total,sum_range_succ,sum_range_succ,add_sub_add_comm,add_mul]
    exact (ht.mono le_rfl (min_le_left ..) le_rfl).add
      (hu.mono le_rfl (min_le_right ..) le_rfl) (by omega) (lt_min hc' hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Exact
end
