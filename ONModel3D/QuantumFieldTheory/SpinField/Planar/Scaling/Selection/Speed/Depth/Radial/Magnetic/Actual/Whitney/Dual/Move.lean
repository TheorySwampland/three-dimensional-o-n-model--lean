module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Dual.Swap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Read the moving signed trial over the original law, allowing one fixed position cost at any prescribed accuracy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Dual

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

variable (h : Stream.Data ν δ hc β r μ hκ l y hp hq hh V D hN hs)
    (f : Trial hc β hκ l y hq hh S H F T j)
    (g : Trial hc β hκ l y hp hhp S P Gp Tp j)

open Reverse (Test lift)
open Chain.Scale.Report (distance)

def moved (hκ : 0 < κ) (hq : ∀ s, Lower (q s) κ) (p : Time → Letters A)
    (S : ℕ → ℕ) (Gp : ∀ s : Time, Reverse.Row A (S s.1)) (s : Time) :=
  swap (positive (hq s) hκ) (p s) (Gp s)

include h g in
theorem small :
    ∃ k ≥ (2:ℕ), ∀ B > (0:ℝ), ∃ a : ℕ, ∀ᶠ s in slice l y B, Cost (q s) k a (y s.1^6)
      (moved hκ hq p S Gp s) := by
  obtain ⟨k,hk,h'⟩ := g.small
  refine ⟨max 2 k,le_max_left ..,fun B hB => ?_⟩
  obtain ⟨a,ha⟩ := Stream.small_row h.positive h' hB
  obtain ⟨b,hb⟩ := h.low B hB
  have hy := scale_slice h.positive B
  refine ⟨max b (a+1),?_⟩
  filter_upwards [ha,hb,hy.pos,hy.zero.eventually_le_const zero_lt_one,
    absorb_nat hy (by decide : 6 < 7) 6] with s h₀ h₁ hz hu hv
  refine (swap_cost (positive (hq s) hκ) (by omega) (by positivity) (by positivity)
    h₁ h₀ (positive (hp s) hκ)).mono (by positivity) le_rfl le_rfl ?_
  linarith only [hv,pow_le_pow_of_le_one hz.le hu (by decide : 7 ≤ 8)]

def Accurate {p q : Letters A} (hp : ∀ S x, 0 < entries p S x)
    (hq : ∀ S x, 0 < entries q S x) {N : ℕ} (G Gp : Reverse.Row A N)
    (a : ℕ) (M : ℝ) : Prop :=
  ∀ n (hn : n ≤ N) (f : Test A n), (∀ u, |f u| ≤ 1) →
    |G (Reverse.lift hn f) -
      (Gp (Reverse.lift hn f) + Update.average hp n f - Update.average hq n f)| ≤
        M*(1+(n:ℝ))^a

include h g in
set_option maxHeartbeats 600000 in
theorem read (d : ℕ) (B : ℝ) (hB : 0 < B) :
    ∃ a : ℕ, ∀ᶠ s in slice l y B, Accurate (positive (hp s) hκ) (positive (hq s) hκ)
      (moved hκ hq p S Gp s) (Gp s) a (y s.1^d) := by
  obtain ⟨k,hk,h'⟩ := g.small
  obtain ⟨b,hb⟩ := Stream.small_row h.positive h' hB
  obtain ⟨a,ha⟩ := h.near ((d+1)*k) (hk.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos d))) B hB
  obtain ⟨w,hw⟩ := h.high (d+1) B hB
  have hy := scale_slice h.positive B
  refine ⟨max (b+1+a*(d+1)) w,?_⟩
  filter_upwards [hb,ha,hw,hy.pos,hy.zero.eventually_le_const zero_lt_one,
    absorb_nat hy (Nat.lt_succ_self d) (4*3^(d+1)+1)] with s hb ha hw hs hu ht n hn F hF
  refine (swap_near (positive (hp s) hκ) (positive (hq s) hκ) (by omega)
    (Nat.succ_pos d) ha hw (by positivity) hb (by positivity) hn hF).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h₁ := mul_le_of_le_one_right (show 0 ≤ 4*3^(d+1)*(y s.1)^(d+1) by positivity)
    (pow_le_one₀ hs.le hu (n := 7))
  rw [mul_right_comm]
  refine (add_le_add h₁ le_rfl).trans ?_
  rw [← add_one_mul]
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Dual
end
