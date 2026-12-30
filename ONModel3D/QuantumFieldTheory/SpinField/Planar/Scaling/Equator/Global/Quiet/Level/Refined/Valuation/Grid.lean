module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Valuation.Commute
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Three coordinate partitions suffice on the sphere. Removing their
product recovers the primitive on pairs separated in some direction.
Comparing two products requires only charges inside the small windows
of one or the other product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Valuation

open Finset

variable {ι : Type*} [DecidableEq ι] {S U W : Finset ι} {i j k l : ι}
    {f g : Finset ι → ℝ}

variable {test wide : ι → ι → Prop} {ok : Finset ι → Prop}

structure Grid (ι : Type*) where
  x : Strips ι
  y : Strips ι
  z : Strips ι

namespace Grid

variable (p q : Grid ι) {A B : Finset ι}

def project (f : Finset ι → ℝ) := p.x.project (p.y.project (p.z.project f))

def energy (f : Finset ι → ℝ) := f - p.project f

theorem sub (f g : Finset ι → ℝ) : p.project (f-g) = p.project f - p.project g := by
  simp only [project,Strips.project_sub]

theorem commute_strip (a : Strips ι) (f : Finset ι → ℝ) :
    p.project (a.project f) = a.project (p.project f) := by
  rw [project,project,p.z.commute a,p.y.commute a,p.x.commute a]

theorem commute (f : Finset ι → ℝ) :
    p.project (q.project f) = q.project (p.project f) := by
  unfold project
  rw [p.z.commute q.x,p.y.commute q.x,p.x.commute q.x,
    p.z.commute q.y,p.y.commute q.y,p.x.commute q.y,
    p.z.commute q.z,p.y.commute q.z,p.x.commute q.z]

theorem compare (f : Finset ι → ℝ) :
    p.energy f - q.energy f = q.project (p.energy f) - p.project (q.energy f) := by
  simp only [energy,sub,p.commute q]
  funext S
  simp only [Pi.sub_apply]
  ring

def separated (i j : ι) : Prop :=
  ¬(p.x.close i j ∧ p.y.close i j ∧ p.z.close i j)

theorem four_project (f : Finset ι → ℝ)
    (h : ∀ i ∈ A, ∀ j ∈ B, p.separated i j) : four (p.project f) U A B = 0 := by
  refine p.x.four_zero_of fun U₁ A₁ B₁ _ ha hb h₁ => ?_
  refine p.y.four_zero_of fun U₂ A₂ B₂ _ hc hd h₂ => ?_
  refine p.z.four_zero_of fun U₃ A₃ B₃ _ he hf h₃ => ?_
  by_cases hA : A₃ = ∅
  · rw [hA,four_zero]
  by_cases hB : B₃ = ∅
  · rw [hB,four_swap,four_zero]
  obtain ⟨i,hi⟩ := ne_empty_iff_nonempty.mp hA
  obtain ⟨j,hj⟩ := ne_empty_iff_nonempty.mp hB
  exact (h _ (ha (hc (he hi))) _ (hb (hd (hf hj)))
    ⟨h₁ _ (hc (he hi)) _ (hd (hf hj)),h₂ _ (he hi) _ (hf hj),h₃ _ hi _ hj⟩).elim

theorem four_energy (f : Finset ι → ℝ)
    (h : ∀ i ∈ A, ∀ j ∈ B, p.separated i j) :
    four (p.energy f) U A B = four f U A B := by
  have he := p.four_project (U := U) f h
  simp only [four,energy,Pi.sub_apply] at he ⊢
  linarith only [he]

private theorem restrict (a : Strips ι) (h : ∀ T ⊆ S, f T = g T) :
    a.project f S = a.project g S := by
  have he (k : ℕ) : f (a.level k S) = g (a.level k S) := h _ (filter_subset ..)
  have ht (k : ℕ) : f (a.two k S) = g (a.two k S) := by
    rw [a.two_filter]
    exact h _ (filter_subset ..)
  simp only [Strips.project,he,ht]

theorem unchanged (a : Strips ι) (ha : a.gap wide)
    (ho : ∀ {U S}, ok S → U ⊆ S → ok U)
    (he : ∀ U A B, Cut wide ok U A B → four f U A B = four g U A B)
    (hs : ok S) :
    a.project (f-g) S = (f-g) S := by
  rw [Strips.project_sub,Pi.sub_apply,Pi.sub_apply]
  have hh : a.project f S - f S = a.project g S - g S := by
    rw [a.telescope,a.telescope]
    exact Finset.sum_congr rfl fun k _ => he _ _ _ (a.cut k ha ho hs)
  linarith only [hh]

theorem intrinsic (hx : p.x.gap wide) (hy : p.y.gap wide) (hz : p.z.gap wide)
    (ho : ∀ {U S}, ok S → U ⊆ S → ok U)
    (he : ∀ U A B, Cut wide ok U A B → four f U A B = four g U A B)
    (hs : ok S) :
    p.energy f S = p.energy g S := by
  have hh : p.project (f-g) S = (f-g) S := by
    rw [project]
    refine (restrict p.x ?_).trans (unchanged p.x hx ho he hs)
    intro T ht
    refine (restrict p.y ?_).trans (unchanged p.y hy ho he (ho hs ht))
    exact fun _ hu => unchanged p.z hz ho he (ho hs (hu.trans ht))
  rw [sub,Pi.sub_apply,Pi.sub_apply] at hh
  rw [energy,energy,Pi.sub_apply,Pi.sub_apply]
  linarith only [hh]

end Grid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Valuation
