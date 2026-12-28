module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Extra
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Prefix

/-! Full-shell integration of the prediction gain under a magnetic
prefix. All earlier observations stay in the prior. In particular the
height does not vary inside the law of the prefix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Problem

open MeasureTheory StatisticalMechanics Finset UniqueCFT.Entropy
open Budget.Trial
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open LayerBridge.Exterior (read)
open ProbabilityTheory InformationTheory
open scoped ENNReal

variable {n B : ℕ} {M δ m X : ℝ} (g : Problem n M δ m B)
    {i : Fin n} {A : Finset Magnetic.Tag}

def hiddenPrice (X : ℝ) (i : Fin n) (u : Fin n → ℝ) (A : Finset Magnetic.Tag)
    (w : g.Coordinates i → ℝ) (t : ℝ) (p : Magnetic.Sample) :=
  ENNReal.ofReal (∑ z, w z * Fisher.more g.μ X g.W g.J (g.P \ g.J)
    (g.seen i.val u).toRight A (g.color i) (g.initialWeight X i u)
      (g.velocity X i) p t z)

def magneticPrice (X : ℝ) (i : Fin n) (u : Fin n → ℝ) (A : Finset Magnetic.Tag)
    (w : g.Coordinates i → ℝ) (t : ℝ) :=
  ∫⁻ p, g.hiddenPrice X i u A w t p ∂Magnetic.law g.μ X A

theorem hiddenPrice_meas (X : ℝ) (i : Fin n) (u : Fin n → ℝ) (A : Finset Magnetic.Tag)
    (w : g.Coordinates i → ℝ) :
    Measurable (Function.uncurry (g.hiddenPrice X i u A w)) := by
  have hp : g.P \ g.J ⊆ g.W := sdiff_subset.trans g.P_local
  exact (Finset.measurable_fun_sum _ fun z _ => measurable_const.mul
    (Fisher.measurable_more g.μ X g.J hp _ _ (g.color_continuous i) _ _ z)).ennreal_ofReal

theorem magneticPrice_meas (X : ℝ) (i : Fin n) (u : Fin n → ℝ) (A : Finset Magnetic.Tag)
    (w : g.Coordinates i → ℝ) :
    Measurable (g.magneticPrice X i u A w) :=
  (g.hiddenPrice_meas X i u A w).lintegral_prod_right'

theorem prefix_kl (X : ℝ) (hb : 0 < B) (hδ : 0 < δ)
    (u : Fin n → ℝ) (ha : ∀ j ∈ A, j.2.1 ⊆ g.center i) :
    let D := (g.seen i.val u).toRight
    let P := g.P \ g.J
    (∫⁻ p, ∫⁻ e, klDiv ((Magnetic.refined g.μ X g.W g.J D A p P e).toMeasure.map (read (g.ring i)))
        ((Magnetic.state g.μ X g.W g.J D A p).toMeasure.map (read (g.ring i)))
      ∂Magnetic.reading g.μ X g.W g.J D A p P ∂Magnetic.law g.μ X A) ≤
      g.amount X i.val u := by
  intro D P
  have hP : P ⊆ g.W := sdiff_subset.trans g.P_local
  have hQ : g.ring i ⊆ g.W := (g.ring_outer hδ i).trans sdiff_subset
  have ht := (g.cost_order hδ i).1.mono_right (g.ring_outer hδ i)
  have hd : ∀ j ∈ D, j.1 ∈ g.W :=
    fun j hj => g.seen_local i.val u (mem_image_of_mem (Sum.elim id Prod.fst) (mem_toRight.mp hj))
  have ha' : ∀ j ∈ A, j.2.1 ⊆ g.W := fun j hj =>
    (ha j hj).trans ((g.middle_seen hδ i).trans hQ)
  have hu : Magnetic.Inside g.W (g.history i u A) :=
    Magnetic.inside_labels.mpr ⟨g.seen_local _ _, ha'⟩
  have he : White.labels g.J D = g.seen i.val u := by
    have hx := Shell.labels_eq (g.seen i.val u)
    rwa [g.seen_truth] at hx
  refine (Fisher.expected_kl g.μ X (g.resamples hb) g.jin hP hd ha'
    disjoint_sdiff hQ (ht.mono_left sdiff_subset)).trans ?_
  rw [he]
  have hq : g.ring i \ g.J ⊆ g.W := sdiff_subset.trans hQ
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (g.prefix_cost (Q := g.ring i \ g.J) X hb hδ u ha
    (sdiff_subset.trans (g.ring_outer hδ i))))
  change cmi _ _ (g.history i u A) _ ≤ _
  rw [← Magnetic.local_cmi _ _ (Magnetic.inside_truth.mpr hP) hu (Magnetic.inside_truth.mpr hq),
    ← Magnetic.local_cmi _ _ (Magnetic.inside_truth.mpr g.P_local) hu
      (Magnetic.inside_truth.mpr hq)]
  exact (Magnetic.submodular (g.resamples hb) X).cmi_mono
    (image_mono _ (image_mono _ sdiff_subset)) (Subset.refl _)
    (Magnetic.old_disjoint (truth_disjoint (ht.mono_right sdiff_subset)))

theorem magneticPrice_le (hx : 0 ≤ X) (hb : 0 < B) (hδ : 0 < δ)
    {u : Fin n → ℝ} (hu : u ∈ cube (Fin n)) (ha : ∀ j ∈ A, j.2.1 ⊆ g.center i)
    {b : ℝ} (hb' : 0 ≤ b) (w : g.Coordinates i → ℝ)
    (hw : ∀ z, w z ≤ b * (g.L / M / X))
    (hs : ∀ z, z.1.val ∉ g.center i → w z = 0) :
    (∫⁻ t in Set.Icc (0:ℝ) 1, g.magneticPrice X i u A w t) ≤
      ENNReal.ofReal (2*b) * g.amount X i.val u := by
  let D := (g.seen i.val u).toRight
  let P := g.P \ g.J
  have hp : P ⊆ g.W := sdiff_subset.trans g.P_local
  have hk := g.prefix_kl X hb hδ u ha
  dsimp only at hk
  unfold magneticPrice
  rw [lintegral_lintegral_swap (g.hiddenPrice_meas X i u A w).aemeasurable]
  refine le_trans ?_ (mul_le_mul_right hk _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun p => ?_
  exact g.mask_read hx hδ i hu (Magnetic.state g.μ X g.W g.J D A p)
    (Magnetic.angleLaw g.μ X g.W g.J D A p P) (Magnetic.refined g.μ X g.W g.J D A p P)
    (Magnetic.refined_measurable ..) (Magnetic.mixture g.μ X D A p hp).symm
    hb' w hw hs (Subset.refl _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Problem
end
