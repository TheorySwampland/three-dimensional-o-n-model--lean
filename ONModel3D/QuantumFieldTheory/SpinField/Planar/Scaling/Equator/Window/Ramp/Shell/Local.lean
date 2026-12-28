module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual.Density
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Entropy on a resampled window inside a finite free volume.
A deterministic extension outside that volume can have infinite
relative entropy, so only coordinates in the local window are retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open Critical NonGaussian White
open Stress.Fixed.Construction.Displacement.Report

open Window.Ramp.Dual

variable {ν : Channel.State} {U J : Finset Site} {A : Finset Label} {D : Finset Tag}

def site (l : Label) : Site := Sum.elim id Prod.fst l

def restrict (U : Finset Site) (A : Finset Label) := A.filter fun l => site l ∈ U

def agrees (U : Finset Site) : Agreement Label Sample :=
  fun i x y => site i ∈ U → same i x y

theorem restrict_uses {f : Sample → ℝ} :
    Uses (agrees U) A f ↔ Uses same (restrict U A) f := by
  constructor
  · exact fun h x y he => h x y fun i hi hU => he i (mem_filter.mpr ⟨hi, hU⟩)
  · exact fun h x y he => h x y fun i hi =>
      he i (mem_filter.mp hi).1 (mem_filter.mp hi).2

theorem independent (U : Finset Site) : Dual.Independent (agrees U) base := by
  intro i
  obtain ⟨Ω, inst, ⟨w⟩⟩ := White.independent i
  exact ⟨Ω, inst, ⟨⟨w.ρ, w.put, w.fresh, fun x z j hj _ => w.fixed x z j hj,
    fun x y z j hj hU => w.matchAt x y z j (hj.imp_right (fun h => h hU))⟩⟩⟩

theorem labels_eq (A : Finset Label) : labels A.toLeft A.toRight = A := by
  ext i
  cases i <;> simp [labels, truth]

theorem inside (U : Finset Site) (A : Finset Label) :
    (restrict U A).toLeft ⊆ U ∧ ∀ j ∈ (restrict U A).toRight, j.1 ∈ U := by
  constructor
  · exact fun _ hi => (mem_filter.mp (mem_toLeft.mp hi)).2
  · exact fun _ hi => (mem_filter.mp (mem_toRight.mp hi)).2

theorem bounded (hν : ResamplesWindow betaChi U ν) (X : ℝ) :
    Dual.Bounded (agrees U) base (White.law ν X) := by
  intro A
  have h := law_density X hν (inside U A).1 (inside U A).2
  rw [labels_eq] at h
  refine ⟨∫ p, Real.log (density ν X U (restrict U A).toLeft (restrict U A).toRight p)
    ∂White.law ν X, ?_⟩
  rintro _ ⟨u,hu,rfl⟩
  exact h.bound u (restrict_uses.mp hu)

def H (ν : Channel.State) (X : ℝ) (U : Finset Site) (A : Finset Label) :=
  White.H ν X (restrict U A)

theorem H_eq (ν : Channel.State) (X : ℝ) (U : Finset Site) (A : Finset Label) :
    H ν X U A =
      (∑ i ∈ A, if site i ∈ U then charge ν X i else 0) -
        cost (agrees U) base (White.law ν X) A := by
  have he : values same base (White.law ν X) (restrict U A) =
      values (agrees U) base (White.law ν X) A := by
    ext r
    simp only [values, Set.mem_ofPred_eq, restrict_uses]
  rw [H, White.H, cost, he, cost]
  exact congrArg (· - _) (sum_filter _ _)

theorem submodular (hν : ResamplesWindow betaChi U ν) (X : ℝ) :
    Submodular (H ν X U) := by
  intro A B
  have hs := (independent U).submodular (bounded hν X) A B
  have he := sum_union_inter (s₁ := A) (s₂ := B)
    (f := fun i => if site i ∈ U then charge ν X i else 0)
  simp only [H_eq]
  linarith only [hs, he]

theorem H_of_subset (ν : Channel.State) (X : ℝ) (ha : sites A ⊆ U) :
    H ν X U A = White.H ν X A := by
  have he : restrict U A = A := filter_true_of_mem fun _ h => ha (mem_image_of_mem _ h)
  rw [H, he]

private theorem density_insert (ν : Channel.State) (X : ℝ) (U : Finset Site)
    {j : Tag} (hj : j ∉ D) (hi : j.1 ∈ J) (p : Sample) :
    density ν X U J (insert j D) p = density ν X U J D p * Real.exp (entry X j p) := by
  unfold White.density
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  have he := entry_on (X := X) (j := j) (x := fill (U \ J) (p, η)) (y := p)
    (by simp [fill, fillRegion, hi]) rfl
  simp only [White.weight, sum_insert hj, he, Real.exp_add]
  ring

private theorem insert_formula (hν : ResamplesWindow betaChi U ν) (X : ℝ)
    (hJ : J ⊆ U) (hD : ∀ j ∈ D, j.1 ∈ U) {j : Tag} (hj : j ∉ D) (hi : j.1 ∈ J) :
    White.H ν X (insert (Sum.inr j) (labels J D)) = White.H ν X (labels J D) := by
  have hn : Sum.inr j ∉ labels J D := by simp [labels, truth, hj]
  have he : insert (Sum.inr j) (labels J D) = labels J (insert j D) := by
    simp [labels, union_insert]
  have hu : ∀ k ∈ insert j D, k.1 ∈ U := by
    intro k hk
    rcases mem_insert.mp hk with rfl|h
    · exact hJ hi
    · exact hD _ h
  rw [White.H, White.H, sum_insert hn, charge, he, cost_eq X hν hJ hu, cost_eq X hν hJ hD]
  simp only [density_insert ν X U hj hi, Real.log_mul (density_pos _ _ _ _ _ _).ne'
    (Real.exp_ne_zero _), Real.log_exp]
  rw [integral_add (log_integrable ν X U J D) (score_integrable ν X j)]
  ring

theorem known (hν : ResamplesWindow betaChi U ν) (X : ℝ) (A : Finset Label)
    (i : Site) (v : ℝ) (hi : Sum.inl i ∈ A) :
    H ν X U (insert (Sum.inr (i,v)) A) = H ν X U A := by
  by_cases hh : i ∈ U
  · have hr : restrict U (insert (Sum.inr (i,v)) A) = insert (Sum.inr (i,v)) (restrict U A) := by
      ext l
      simp only [restrict, mem_filter, mem_insert]
      by_cases hl : l = Sum.inr (i, v)
      · subst l
        have h : site (Sum.inr (i,v)) ∈ U := hh
        simp [h]
      · simp [hl]
    rw [H, H, hr]
    by_cases hk : Sum.inr (i,v) ∈ restrict U A
    · rw [insert_eq_of_mem hk]
    have he := insert_formula hν X (inside U A).1 (inside U A).2
      (j := (i,v)) (by simpa only [mem_toRight] using hk)
      (mem_toLeft.mpr (mem_filter.mpr ⟨hi,hh⟩))
    rwa [labels_eq] at he
  · apply congrArg (White.H ν X)
    ext l
    simp only [restrict, mem_filter, mem_insert]
    by_cases hl : l = Sum.inr (i, v)
    · subst l
      have h : site (Sum.inr (i,v)) ∉ U := hh
      simp [h]
    · simp [hl]

theorem generate (hν : ResamplesWindow betaChi U ν) (X : ℝ)
    {B E : Finset Label} (h : ∀ i ∈ sites E, Sum.inl i ∈ B) :
    H ν X U (B ∪ E) = H ν X U B := by
  induction E using Finset.induction_on with
  | empty => simp
  | @insert x E hx ih =>
    have hk : Sum.inl (Sum.elim id Prod.fst x) ∈ B :=
      h _ (mem_image_of_mem _ (mem_insert_self _ _))
    have he := ih (fun i hi => h _ (image_mono (Sum.elim id Prod.fst) (subset_insert x E) hi))
    rw [union_insert]
    cases x with
    | inl i =>
      exact (congrArg (H ν X U)
        (insert_eq_of_mem (mem_union_left E (show Sum.inl i ∈ B from hk)))).trans he
    | inr iv => exact (known hν X (B ∪ E) iv.1 iv.2 (mem_union_left E hk)).trans he

theorem private_channels (hν : ResamplesWindow betaChi U ν) (X : ℝ) (A : Finset Label)
    {B E : Finset Label} (h : ∀ i ∈ sites E, Sum.inl i ∈ B) : cmi (H ν X U) A B E = 0 := by
  rw [cmi, generate hν X h, generate hν X (fun i hi => mem_union_right A (h i hi))]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell
end
