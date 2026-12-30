module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive.Adjacent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Transfer one-step estimates to every admissible translate of
the physical trajectory and to constant positive trials. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive

open Filter Finset MeasureTheory Reference
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (grouped combine)
open Recovery.Letter.Restart.Symmetry (Group3)
open Selection.Meet.Reading (positive)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Tier (Route Symmetric Respects average)
open Balance (Schedule Screened Charged Update)

local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m I : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {β : Group3 →* Equiv.Perm A} {κ δ η d D d' D' : ℝ} {hκ : 0 < κ}
    {μ : Schedule} {r : Route A (Word A m)} {ν : ProbabilityMeasure Ω}

variable {l l₀ : Filter ℕ} {w : ℕ → ℝ}

def spreadLayers (f : ℕ → ∀ r, Word A r → ℝ) (n : ℕ) (j : ℤ) := f (Depth.move j n)

structure Backing (β : Group3 →* Equiv.Perm A) (ν : ProbabilityMeasure Ω)
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (δ : ℝ) (μ : Schedule)
    (r : Route A (Word A m)) (l : Filter ℕ)
    (p : ℕ → Letters A) (f : ℕ → ∀ n, Word A n → ℝ) : Prop where
  homogeneous : ∀ n, Homogeneous (p n)
  coarse : ∀ᶠ n in l, Coarsened ν hc κ δ (p n) (p (n+1))
  stage : ∀ I : ℕ, 1 ≤ I → ∃ d > (0:ℝ), ∃ D > (0:ℝ), ∀ᶠ n in l,
    Adjacent β K hκ μ r I d D (p n) (p (n+1)) (f n) (f (n+1))

theorem Along.actual {P : ℕ → ℕ → Prop} (hP : ∀ᶠ n in l₀, P n (n+1))
    (hw : Meet.PositiveScale l₀ w) (hr : Reserve l₀ w) (hl : l ≤ l₀) (ht : l₀ ≤ atTop) (t : ℕ) :
    Along l w fun n j => P (Depth.move j (n+t)) (Depth.move (j+1) (n+t)) := by
  intro B
  have hs : ∀ᶠ i in l₀, 0 < i ∧ P i (i+1) :=
    ((eventually_gt_atTop 0).filter_mono ht).and hP
  filter_upwards [(hr.all hw hs (B+t)).filter_mono hl,hw.large.filter_mono hl]
    with n h h₀ j hj
  have hdist : Nat.dist n (Depth.move j (n+t)) ≤ j.natAbs+t := by
    unfold Nat.dist Depth.move
    omega
  have hb : (Nat.dist n (Depth.move j (n+t)):ℝ) ≤ (B+t)*Meet.window w n := by
    refine (Nat.cast_le.mpr hdist).trans ?_
    rw [Nat.cast_add,add_mul]
    exact add_le_add hj (le_mul_of_one_le_right (Nat.cast_nonneg _) h₀)
  obtain ⟨h₁,h₂⟩ := h _ hb
  rw [show Depth.move (j+1) (n+t) = Depth.move j (n+t)+1 by
    unfold Depth.move at h₁ ⊢
    omega]
  exact h₂

variable {p : ℕ → Letters A} {f : ℕ → ∀ n, Word A n → ℝ}

theorem Backing.moving (h : Backing β ν hc hκ δ μ r l₀ p f)
    (hw : Meet.PositiveScale l₀ w) (hr : Reserve l₀ w) (hl : l ≤ l₀) (ht : l₀ ≤ atTop) (t : ℕ) :
    Prepared β K hκ μ r l w (fun n => Report.layers p (n+t))
      (fun n => spreadLayers f (n+t)) := by
  refine ⟨.of_forall fun _ _ => h.homogeneous _,?_⟩
  intro I hI
  obtain ⟨d,hd,D,hD,h₀⟩ := h.stage I hI
  exact ⟨d,hd,D,hD,Along.actual (P := fun i j =>
    Adjacent β K hκ μ r I d D (p i) (p j) (f i) (f j)) h₀ hw hr hl ht t⟩

theorem Backing.along (h : Backing β ν hc hκ δ μ r l₀ p f)
    (hw : Meet.PositiveScale l₀ w) (hr : Reserve l₀ w) (hl : l ≤ l₀) (ht : l₀ ≤ atTop) :
    Along l w fun n j => Coarsened ν hc κ δ (Report.layers p n j) (Report.layers p n (j+1)) :=
  Along.actual (P := fun i j => Coarsened ν hc κ δ (p i) (p j)) h.coarse hw hr hl ht 0

theorem constant (h : ∀ I : ℕ, 1 ≤ I → ∃ d > (0:ℝ), ∃ D > (0:ℝ), ∀ᶠ n in l,
    Adjacent β K hκ μ r I d D (p n) (p n) (f n) (f n)) :
    Prepared β K hκ μ r l w (fun n _ => p n) (fun n _ => f n) := by
  constructor
  · obtain ⟨_,_,_,_,hm⟩ := h 1 le_rfl
    exact hm.mono fun _ h _ => h.base.homogeneous
  intro I hI
  obtain ⟨d,hd,D,hD,hm⟩ := h I hI
  exact ⟨d,hd,D,hD,fun _ => hm.mono fun _ h _ _ => h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive
