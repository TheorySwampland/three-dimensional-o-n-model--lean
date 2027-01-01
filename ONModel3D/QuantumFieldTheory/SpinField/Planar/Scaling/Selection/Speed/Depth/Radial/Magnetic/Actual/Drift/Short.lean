module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Placement.Point
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Restrict the physical comparison to bounded displacements
at all times of a logarithmic strip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift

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


open Residual (on_slice slot time_limit)
open Actual.Stream (Data Match correction)
open Offset
open Real (exp)
open NonGaussian

variable {H : Time → Layers A} {F : ∀ s : Time, Reverse.Row A (S s.1)}
    {k j n B : ℕ} {g : Filter ℕ} {Z : ℕ → ℕ → Letters A}
    {R a : ℕ → ℕ} {x : ℕ → X}


set_option maxHeartbeats 1000000 in
theorem short (h : Data ν δ hc β r μ hκ l y hp hq hh V D hN hs)
    (hm : Match l y hh S V H (correction hκ hq p S) F (order j) k)
    (B : ℕ) (hS : ∀ᶠ s in l, m+room B (length y s) ≤ S s)
    (he : -(j:ℝ) < ε) :
    ∀ᶠ s in slice l y (2*B+1),
      Change (q s) 1 (max k 4) (room B (length y s.1)) m (gain ε (length y s.1)) (F s) := by
  let K := 2*(B:ℝ)+1
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨a,ha⟩ := (hm.2 K hK).1
  obtain ⟨b,hb⟩ := h.high (order j) K hK
  obtain ⟨_,_,_,_,hp'⟩ := h.edges 1 le_rfl K hK
  have ht := time_limit l y K
  have hL := (length_top h.positive).comp ht
  have hc' := Offset.charge (B+2) (max b a) 16 (by norm_num) he
  filter_upwards [ha,hb,hp',ht.eventually hS,ht.eventually h.positive.pos,
    ht.eventually (level_price h.positive j),hL.eventually hc',hL.eventually_ge_atTop (m+1)]
      with s ha hb hp' hS hy hy' hc' hL
  obtain ⟨_,_,_,_,he',_⟩ := hp'
  have hm' : m+1 ≤ length y s.1 := hL
  intro n hn v hv hv' hz f T hf
  have hi := level he'.base.homogeneous (hh s) hb (gain_one (Nat.cast_nonneg _) _)
    hy' (show 1 • v ∈ box m by rwa [one_smul]) ((Nat.add_le_add_left hn m).trans hS)
    hv' hz f ha hm.1 (pow_pos hy _).le hf
  rw [gain,← Real.exp_neg,← neg_mul] at hi
  have hr : m+n ≤ room (B+2) (length y s.1) :=
    room_sum (by omega) (room_base (by omega) (by omega))
      (hn.trans (room_mono (Nat.le_succ _) _))
  exact hi.trans (mul_le_mul_of_nonneg_right (hc' _ hr) ((Reverse.normAt_nonneg ..).trans hf))

theorem index (hy : PositiveScale l y) (B : ℕ)
    {P : Time → Prop} (he : ∀ᶠ s in slice l y (2*B+1), P s)
    (R a : ℕ → ℕ) : ∀ᶠ s in l, ∀ i, Near B (length y s) (R (a s)) i →
      ∃ z : ℤ, slot R a (s,z) = i ∧ P (s,z) := by
  filter_upwards [on_slice.mp he,length_bound hy,hy.large] with s he hL hy i hi
  refine ⟨(i:ℤ)-R (a s),by simp [slot],he _ ?_⟩
  have h : (((i:ℤ)-R (a s)).natAbs:ℝ) ≤ B*(length y s:ℝ) := by
    unfold Near at hi
    exact_mod_cast (show ((i:ℤ)-R (a s)).natAbs ≤ B*length y s by omega)
  linarith only [h,hy,mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg B)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift
end
