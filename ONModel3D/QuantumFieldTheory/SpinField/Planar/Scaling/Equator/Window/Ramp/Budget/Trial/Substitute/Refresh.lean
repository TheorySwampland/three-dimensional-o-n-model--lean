module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Redraw

/-! The reweighted law is disintegrated with respect to a fresh Haar
terminal. This keeps all old reports on the same field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

open MeasureTheory StatisticalMechanics Finset
open NonGaussian (betaChi)
open Critical
open Stress.Fixed.Construction.Displacement.Report
open Magnetic (Sample Tag On fill)
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {ν : Channel.State} {J W P Z U L : Finset Site} {D : Finset White.Tag}
    {A : Finset Tag} {X : ℝ}

private theorem on_increment (ν : Channel.State) (J P W : Finset Site)
    (D : Finset White.Tag) (A : Finset Tag) :
    On (J ∪ W ∪ P) D A (fun p => increment ν J P W p.1.1) := by
  intro p q h _ _
  dsimp only
  rw [increment_eq ν J P W p, increment_eq ν J P W q]
  have ht (V : Finset Site) (hv : V ⊆ J ∪ W ∪ P) :
      actual ν V p.1.1 = actual ν V q.1.1 :=
    actual_eq ν (p := p) (q := q) (fun i hi => h i (hv hi))
  have hj : J ⊆ J ∪ W := subset_union_left
  unfold initial
  rw [ht _ (Subset.refl _), ht _ subset_union_left, ht _ (union_subset_union hj (Subset.refl _)),
    ht _ (hj.trans subset_union_left)]

/-- Integrating with the inverse information density amounts to redrawing
the terminal from its original conditional distribution. -/
theorem redraw (h₁ : ResamplesWindow betaChi (J ∪ W ∪ P) ν)
    (h₂ : ResamplesWindow betaChi (J ∪ W) ν)
    (hd : ∀ j ∈ D, j.1 ∈ J ∪ W) (ha : ∀ j ∈ A, j.2.1 ⊆ J ∪ W)
    (hp : Disjoint P (J ∪ W)) (X : ℝ)
    {f : Sample → ℝ≥0∞} (hf : Measurable f) (hu : On (J ∪ W ∪ P) D A f) :
    (∫⁻ p, f p * ENNReal.ofReal (Real.exp (-increment ν J P W p.1.1)) ∂Magnetic.law ν X A) =
      ∫⁻ y, ∫⁻ p, f (fill P (p,y)) * ENNReal.ofReal (initial ν J P (fill P (p,y)))
        ∂Magnetic.law ν X A ∂reference 2 P := by
  let g := fun p : Sample => f p * ENNReal.ofReal (Real.exp (-increment ν J P W p.1.1))
  have hg : Measurable g := hf.mul
    (((increment_measurable ν J P W).comp measurable_fst.fst).neg.exp.ennreal_ofReal)
  have hu' : On (J ∪ W ∪ P) D A g := by
    intro p q hs hn hm
    exact congrArg₂ (· * ·) (hu p q hs hn hm)
      (congrArg (fun v => ENNReal.ofReal (Real.exp (-v)))
        (on_increment ν J P W D A p q hs hn hm))
  let k := fun p => g p * ENNReal.ofReal (Magnetic.weight ν X (J ∪ W ∪ P) D A p)
  have hk : Measurable k := hg.mul (Magnetic.measurable_weight ..).ennreal_ofReal
  have h := Magnetic.refresh_fill P
  rw [Magnetic.full X h₁ (fun i hi => mem_union_left _ (hd i hi))
    (fun j hj => (ha j hj).trans subset_union_left) hg hu', ← h.lintegral_comp hk,
    lintegral_prod_symm (fun v => k (fill P v)) (hk.comp h.measurable).aemeasurable]
  refine lintegral_congr fun y => ?_
  have hF : Measurable (fun p => fill P (p,y)) := h.measurable.comp measurable_prodMk_right
  have hm : Measurable (fun p => f (fill P (p,y)) *
      ENNReal.ofReal (initial ν J P (fill P (p,y)))) :=
    (hf.comp hF).mul ((initial_measurable ..).comp hF).ennreal_ofReal
  have hv : On (J ∪ W) D A (fun p => f (fill P (p,y)) *
      ENNReal.ofReal (initial ν J P (fill P (p,y)))) := by
    intro p q hs hn ha'
    exact congrArg₂ (· * ·) (hu _ _ (fill_union hs y) hn ha')
      (congrArg ENNReal.ofReal (initial_fill_eq ν (p := p) (q := q)
        (fun i hi => hs i (mem_union_left _ hi)) y))
  rw [Magnetic.full X h₂ hd ha hm hv]
  refine lintegral_congr fun p => ?_
  dsimp only [k,g]
  rw [mul_assoc, mul_assoc (f _) (ENNReal.ofReal (initial ..)),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (initial_pos ..).le,
    redraw_weight hd ha hp]

/-- The conditional terminal integrates to one against the old
marginal and a fresh product of angle coordinates. -/
theorem initial_mass (h₁ : ResamplesWindow betaChi (J ∪ P) ν)
    (h₂ : ResamplesWindow betaChi J ν) (hp : Disjoint P J) (X : ℝ) (A : Finset Tag) :
    (∫⁻ y, ∫⁻ p, ENNReal.ofReal (initial ν J P (fill P (p,y))) ∂Magnetic.law ν X A
      ∂reference 2 P) = 1 := by
  have ht := redraw (J := J) (W := ∅) (P := P) (ν := ν) (D := ∅) (A := ∅)
    (by simpa using h₁) (by simpa using h₂) (by simp) (by simp) (by simpa using hp) X
    (f := fun _ => 1) measurable_const (fun _ _ _ _ _ => rfl)
  have hz (σ : Channel.Field) : increment ν J P ∅ σ = 0 := by
    simp only [increment, info, union_empty]
    ring
  simp only [hz, neg_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul,
    lintegral_one, measure_univ] at ht
  apply Eq.trans _ ht.symm
  apply lintegral_congr
  intro y
  have hh : Measurable (fun p => ENNReal.ofReal (initial ν J P (fill P (p,y)))) :=
    ((initial_measurable ..).comp ((Magnetic.measurable_fill P).comp
      measurable_prodMk_right)).ennreal_ofReal
  exact Magnetic.forget ν X (empty_subset A) hh (fun p q he _ => by
    simp only [initial, fill, White.fill, he])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
