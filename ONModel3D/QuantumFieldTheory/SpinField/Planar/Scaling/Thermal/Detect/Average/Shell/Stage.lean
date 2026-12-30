module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One shell with the old panel and all the current readings outside
the candidate region retained, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Shell

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open Critical NonGaussian White
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open Stress.Fixed.Construction.Displacement.Report

open scoped ENNReal

variable {n B : ℕ} {M δ m : ℝ}

namespace Problem
open Scaling.Equator.Window.Ramp.Shell.Problem

variable (g : Problem n M δ m B) (X : ℝ)

variable (β) in
def info (k : ℕ) (u : Fin n → ℝ) : ℝ :=
  cmi (Shell.H (Problem.μ β g) X g.W) (truth g.P) (g.seen k u) (truth (g.outer k))

variable (β) in
def amount (k : ℕ) (u : Fin n → ℝ) : ℝ≥0∞ := ENNReal.ofReal ((Problem.info β g) X k u)

variable (β) in
def budget (i : Fin n) (u : Fin n → ℝ) (A : Finset Site) :=
  cmi (Shell.H (Problem.μ β g) X g.W) (truth g.P) (g.seen i.val u ∪ (g.rest i u A).read) (truth A)

variable (β) in
def gain (i : Fin n) (u : Fin n → ℝ) (A : Finset Site) :=
  cmi (Shell.H (Problem.μ β g) X g.W) (truth g.P) (g.seen (i.val + 1) u) (truth A)

variable (β) in
def cross (i : Fin n) (u : Fin n → ℝ) (A : Finset Site) (L R : Panel) :=
  cmi (Shell.H (Problem.μ β g) X g.W) L.read (g.seen (i.val + 1) u ∪ truth A) R.read

variable (β) in
def left (i : Fin n) (u : Fin n → ℝ) (L : Panel) :=
  cmi (Shell.H (Problem.μ β g) X g.W) (truth g.P) (g.seen (i.val + 1) u ∪ L.read) (truth (g.leftWing i))

variable (β) in
def right (i : Fin n) (u : Fin n → ℝ) (R : Panel) :=
  cmi (Shell.H (Problem.μ β g) X g.W) (truth (g.rightWing i)) (g.seen (i.val + 1) u ∪ R.read)
    (truth (g.outer (i.val + 1)))

theorem incoming (hB : 0 < B) (hδ : 0 < δ) (i : Fin n)
    {u : Fin n → ℝ} (hu : u ∈ Stress.Fixed.Construction.Mesh.Height.Minimum.cube (Fin n)) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    {A : Finset Site} (ha : A ⊆ g.center i) :
    (Problem.budget β g) X i (Function.update u i t) A ≤ (Problem.info β g) X i.val u := by
  rw [budget, g.past hu i ht]
  apply process (submodular ((Problem.resamples g) hB) X) (truth_disjoint (g.cost_order hδ i).1)
    (truth_read _ _)
  apply private_channels ((Problem.resamples g) hB) X
  rw [sites_union, sites_read, sites_truth]
  intro z hz
  have hc : z ∈ g.ring i := union_subset sdiff_subset (ha.trans (g.middle_seen hδ i)) hz
  exact mem_union_right _ ((mem_truth _ _).mpr (g.ring_outer hδ i hc))

private theorem produced (hB : 0 < B) (A F E : Finset Label) {T : Finset Site}
    (h : sites E ⊆ T) : cmi (Shell.H (Problem.μ β g) X g.W) A (F ∪ truth T) E = 0 := by
  apply private_channels ((Problem.resamples g) hB) X
  exact fun z hz => mem_union_right _ ((mem_truth _ _).mpr (h hz))

/-- The true plan can be removed at its own gain. Both auxiliary
panels are generated using private noises. -/
theorem residual (hB : 0 < B) (hδ : 0 < δ) (i : Fin n) (u : Fin n → ℝ)
    {A : Finset Site} {L R : Panel} (ha : A ⊆ g.center i)
    (hl : L.support ⊆ g.leftBand i) (hr : R.support ⊆ g.rightBand i) :
    (Problem.info β g) X (i.val + 1) u ≤ (Problem.gain β g) X i u A +
      ((Problem.left β g) X i u L + (Problem.right β g) X i u R + (Problem.cross β g) X i u A L R) := by
  have hs := (submodular (β := β)) (((Problem.resamples (β := β)) g) hB) X
  have hp := ha.trans (g.center_left hδ i)
  have hq : A ⊆ g.rightWing i := ha.trans sdiff_subset
  obtain ⟨_,hd,hf⟩ := g.cost_order hδ i
  apply (reveal hs (truth_disjoint (hd.mono_right hp)) _ _).trans
  apply add_le_add le_rfl
  apply two_ends hs (truth_disjoint hd) (truth_disjoint hf)
    (truth_disjoint (hd.mono_right hp)) (truth_disjoint (hf.mono_right hq))
    (truth_read _ _) (read_disjoint ((g.separated hδ i).mono hl hr))
  · apply (Problem.produced g) X hB
    rw [sites_union, sites_truth, sites_truth]
    exact union_subset hp (g.next_left hδ i)
  · apply (Problem.produced g) X hB
    rw [sites_union, sites_truth, sites_read]
    exact union_subset hq (hl.trans (g.left_subset hδ i))

theorem terminal (hB : 0 < B) {u : Fin n → ℝ} (hu : u ∈ Stress.Fixed.Construction.Mesh.Height.Minimum.cube (Fin n)) :
    cmi (White.H (Problem.μ β g) X) (truth g.P) (truth g.J ∪ (g.Y u).read) (truth g.Q) ≤
      (Problem.info β g) X n u := by
  have he : g.radius n = 8 / 5 := by simp [Problem.radius]
  have hd : Disjoint g.P (g.outer n) := by
    rw [outer, he]
    exact disjoint_sdiff.mono_left
      (g.P_inside.trans (ball_mono (by norm_num : (1:ℝ) ≤ 8 / 5)))
  rw [← g.end_seen hu]
  apply le_trans _ ((submodular ((Problem.resamples g) hB) X).cmi_mono
    (Subset.refl (truth g.P)) (show truth g.Q ⊆ truth (g.outer n) from image_mono Sum.inl g.end_outer) (truth_disjoint hd))
  have hp : sites (truth g.P) ⊆ g.W := by rw [sites_truth]; exact g.P_local
  have hq : sites (truth g.Q) ⊆ g.W := by rw [sites_truth]; exact g.qin
  have hs := g.seen_local n u
  have h₁ : sites (truth g.P ∪ g.seen n u) ⊆ g.W := by
    rw [sites_union]; exact union_subset hp hs
  have h₂ : sites (g.seen n u ∪ truth g.Q) ⊆ g.W := by
    rw [sites_union]; exact union_subset hs hq
  have h₃ : sites (truth g.P ∪ g.seen n u ∪ truth g.Q) ⊆ g.W := by
    rw [sites_union]; exact union_subset h₁ hq
  unfold cmi
  rw [H_of_subset _ _ h₁, H_of_subset _ _ h₂, H_of_subset _ _ hs, H_of_subset _ _ h₃]

end Problem

variable {X : ℝ} {g : Problem n M δ m B} {i : Fin n} {u : Fin n → ℝ} {a e : ℝ≥0∞}

variable (β) in
def gain (g : Problem n M δ m B) (X : ℝ) (i : Fin n) (u : Fin n → ℝ)
    (t : ℝ) (A : Finset Site) :=
  ENNReal.ofReal ((Problem.gain β g) X i (Function.update u i t) A)

variable (β) in
def bridge (g : Problem n M δ m B) (X : ℝ) (i : Fin n) (u : Fin n → ℝ)
    (t : ℝ) (L R : Panel) (A : Finset Site) :=
  ENNReal.ofReal ((Problem.cross β g) X i (Function.update u i t) A L R)

variable (β) in
/-- Substitution is charged to the incoming true wing. Both auxiliary
estimates condition on the entire current panel, including sites close
to the pinned region. -/
structure Trial (g : Problem n M δ m B) (X : ℝ) (i : Fin n) (u : Fin n → ℝ)
    (a e : ℝ≥0∞) (Ω : Type) [MeasurableSpace Ω] where
  ρ : ProbabilityMeasure Ω
  A : Ω → Finset Site
  measurable : ∀ f : Finset Site → ℝ≥0∞, Measurable fun ω => f (A ω)
  W : Finset Site
  center : W ⊆ g.center i
  subset : ∀ ω, A ω ⊆ W
  magnetic : ℝ → ℝ≥0∞
  substitute : ∀ t ∈ Set.Icc (0:ℝ) 1, (∫⁻ ω, gain β g X i u t (A ω) ∂ρ.toMeasure) ≤
    magnetic t + a * ENNReal.ofReal ((Problem.budget β g) X i (Function.update u i t) W)
  integrate : (∫⁻ t in Set.Icc (0:ℝ) 1, magnetic t) ≤ a * (Problem.amount β g) X i.val u + e
  auxiliary : ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ L R : Panel,
    L.support ⊆ g.leftBand i ∧ R.support ⊆ g.rightBand i ∧
    ENNReal.ofReal ((Problem.left β g) X i (Function.update u i t) L) ≤ e ∧
    ENNReal.ofReal ((Problem.right β g) X i (Function.update u i t) R) ≤ e ∧
    (∫⁻ ω, bridge β g X i u t L R (A ω) ∂ρ.toMeasure) ≤ e

namespace Trial
open Scaling.Equator.Window.Ramp.Shell.Trial

variable {Ω : Type} [MeasurableSpace Ω] (T : Trial β g X i u a e Ω)

theorem point (hB : 0 < B) (hδ : 0 < δ) (hu : u ∈ Stress.Fixed.Construction.Mesh.Height.Minimum.cube (Fin n))
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (Problem.amount β g) X (i.val + 1) (Function.update u i t) ≤
      T.magnetic t + (a * (Problem.amount β g) X i.val u + (e + e + e)) := by
  obtain ⟨L, R, hl, hr, h₁, h₂, h₃⟩ := T.auxiliary t ht
  let f := fun ω => gain β g X i u t (T.A ω)
  let k := fun ω => bridge β g X i u t L R (T.A ω)
  have hm : Measurable f := T.measurable (gain β g X i u t)
  have hs (ω : Ω) : (Problem.amount β g) X (i.val + 1) (Function.update u i t) ≤
      f ω + (e + e + k ω) := by
    apply (ENNReal.ofReal_le_ofReal ((Problem.residual g) X hB hδ i (Function.update u i t)
      ((T.subset ω).trans T.center) hl hr)).trans
    exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl
      (ENNReal.ofReal_add_le.trans (add_le_add
        (ENNReal.ofReal_add_le.trans (add_le_add h₁ h₂)) le_rfl)))
  have hv := lintegral_mono (μ := T.ρ.toMeasure) hs
  rw [lintegral_const, measure_univ, mul_one, lintegral_add_left hm,
    lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one] at hv
  apply hv.trans
  rw [← add_assoc (T.magnetic t)]
  have hi := ENNReal.ofReal_le_ofReal (((Problem.incoming (β := β)) g) X hB hδ i hu ht T.center)
  exact add_le_add ((T.substitute t ht).trans (add_le_add le_rfl (mul_le_mul_right hi _)))
    (add_le_add le_rfl h₃)

include T in
theorem average (hB : 0 < B) (hδ : 0 < δ) (hu : u ∈ Stress.Fixed.Construction.Mesh.Height.Minimum.cube (Fin n)) :
    (∫⁻ t in Set.Icc (0:ℝ) 1, (Problem.amount β g) X (i.val + 1) (Function.update u i t)) ≤
      (a + a) * (Problem.amount β g) X i.val u + (e + e + e + e) := by
  calc
    _ ≤ ∫⁻ t in Set.Icc (0:ℝ) 1,
        T.magnetic t + (a * (Problem.amount β g) X i.val u + (e + e + e)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact T.point hB hδ hu ht
    _ = (∫⁻ t in Set.Icc (0:ℝ) 1, T.magnetic t) +
        (a * (Problem.amount β g) X i.val u + (e + e + e)) := by
      rw [lintegral_add_right _ measurable_const, lintegral_const, Measure.restrict_apply_univ]
      simp [Real.volume_Icc]
    _ ≤ _ := by
      apply (add_le_add T.integrate le_rfl).trans_eq
      rw [add_mul]
      ac_rfl

end Trial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell
end
