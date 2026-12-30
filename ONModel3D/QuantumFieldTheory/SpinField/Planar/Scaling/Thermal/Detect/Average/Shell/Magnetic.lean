module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Adapt
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Replace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Resolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Known
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Submodular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Bill
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Fisher.Reread
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Power
import all ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Joint
import Mathlib.Tactic.Positivity

/-! Full-shell integration of the prediction gain under a magnetic
prefix, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell.Problem

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Shell Scaling.Equator.Window.Ramp.Shell.Problem

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics Finset UniqueCFT.Entropy
open Budget.Trial
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open Stress.Fixed.Construction.Posterior.Precision (signal)
open LayerBridge.Exterior (read continuous_read)
open ProbabilityTheory InformationTheory
open scoped ENNReal

variable {n B : ℕ} {M δ m X : ℝ} (g : Problem n M δ m B)
    {i : Fin n} {A : Finset Magnetic.Tag}

theorem prefix_cost (X : ℝ) (hb : 0 < B) (hδ : 0 < δ)
    (u : Fin n → ℝ) (ha : ∀ j ∈ A, j.2.1 ⊆ g.center i)
    {Q : Finset Site} (hQ : Q ⊆ g.outer i.val) :
    cmi (Magnetic.H (Problem.μ β g) X) (Magnetic.old (truth g.P)) (g.history i u A)
      (Magnetic.old (truth Q)) ≤ (Problem.info β g) X i.val u := by
  have hc := (g.middle_seen hδ i).trans (g.ring_outer hδ i)
  have he : Magnetic.Inside g.W (g.history i u A) :=
    Magnetic.inside_labels.mpr ⟨g.seen_local _ _,
      fun j hj => ((ha j hj).trans hc).trans sdiff_subset⟩
  have hp := Magnetic.inside_truth.mpr g.P_local
  have hq := Magnetic.inside_truth.mpr (hQ.trans sdiff_subset)
  rw [← Magnetic.local_cmi _ _ hp he hq, info, ← Magnetic.local_cmi_old]
  refine process (Budget.Trial.Magnetic.submodular ((Problem.resamples (β := β) g) hb) X)
    (Magnetic.old_disjoint (truth_disjoint (g.cost_order hδ i).1))
    (Magnetic.old_fresh _ _) ?_
  apply Budget.Trial.Magnetic.private_channels ((Problem.resamples (β := β) g) hb) X
  intro j hj
  have hh : Magnetic.support j ⊆ g.outer i.val := by
    rcases mem_union.mp hj with hj|hj
    · obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
      exact (ha k hk).trans hc
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
    exact singleton_subset_iff.mpr (hQ hx)
  exact fun x hx => mem_toLeft.mpr (mem_toLeft.mpr
    (mem_union_right _ (Magnetic.mem_old.mpr ((mem_truth _ _).mpr (hh hx)))))

variable {E : Type} [MeasurableSpace E]

end

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics Finset UniqueCFT.Entropy
open Budget.Trial
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open LayerBridge.Exterior (read)
open ProbabilityTheory InformationTheory
open scoped ENNReal

variable {n B : ℕ} {M δ m X : ℝ} (g : Problem n M δ m B)
    {i : Fin n} {A : Finset Magnetic.Tag}

variable (β) in
def hiddenPrice (X : ℝ) (i : Fin n) (u : Fin n → ℝ) (A : Finset Magnetic.Tag)
    (w : g.Coordinates i → ℝ) (t : ℝ) (p : Magnetic.Sample) :=
  ENNReal.ofReal (∑ z, w z * Fisher.more β (Problem.μ β g) X g.W g.J (g.P \ g.J)
    (g.seen i.val u).toRight A (g.color i) (g.initialWeight X i u)
      (g.velocity X i) p t z)

variable (β) in
def magneticPrice (X : ℝ) (i : Fin n) (u : Fin n → ℝ) (A : Finset Magnetic.Tag)
    (w : g.Coordinates i → ℝ) (t : ℝ) :=
  ∫⁻ p, (Problem.hiddenPrice β g) X i u A w t p ∂Magnetic.law (Problem.μ β g) X A

theorem hiddenPrice_meas (X : ℝ) (i : Fin n) (u : Fin n → ℝ) (A : Finset Magnetic.Tag)
    (w : g.Coordinates i → ℝ) :
    Measurable (Function.uncurry ((Problem.hiddenPrice β g) X i u A w)) := by
  have hp : g.P \ g.J ⊆ g.W := sdiff_subset.trans g.P_local
  exact (Finset.measurable_fun_sum _ fun z _ => measurable_const.mul
    (Fisher.measurable_more (β := β) (Problem.μ β g) X g.J hp _ _ (g.color_continuous i) _ _ z)).ennreal_ofReal

theorem prefix_kl (X : ℝ) (hb : 0 < B) (hδ : 0 < δ)
    (u : Fin n → ℝ) (ha : ∀ j ∈ A, j.2.1 ⊆ g.center i) :
    let D := (g.seen i.val u).toRight
    let P := g.P \ g.J
    (∫⁻ p, ∫⁻ e, klDiv ((Budget.Trial.Magnetic.refined β (Problem.μ β g) X g.W g.J D A p P e).toMeasure.map (LayerBridge.Exterior.read (g.ring i)))
        ((Budget.Trial.Magnetic.state β (Problem.μ β g) X g.W g.J D A p).toMeasure.map (LayerBridge.Exterior.read (g.ring i)))
      ∂Budget.Trial.Magnetic.reading β (Problem.μ β g) X g.W g.J D A p P ∂Magnetic.law (Problem.μ β g) X A) ≤
      (Problem.amount β g) X i.val u := by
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
  refine (Fisher.expected_kl (Problem.μ β g) X ((Problem.resamples (β := β) g) hb) g.jin hP hd ha'
    disjoint_sdiff hQ (ht.mono_left sdiff_subset)).trans ?_
  rw [he]
  have hq : g.ring i \ g.J ⊆ g.W := sdiff_subset.trans hQ
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ ((Problem.prefix_cost (β := β) g) (Q := g.ring i \ g.J) X hb hδ u ha
    (sdiff_subset.trans (g.ring_outer hδ i))))
  change cmi _ _ (g.history i u A) _ ≤ _
  rw [← Magnetic.local_cmi _ _ (Magnetic.inside_truth.mpr hP) hu (Magnetic.inside_truth.mpr hq),
    ← Magnetic.local_cmi _ _ (Magnetic.inside_truth.mpr g.P_local) hu
      (Magnetic.inside_truth.mpr hq)]
  exact (Budget.Trial.Magnetic.submodular ((Problem.resamples (β := β) g) hb) X).cmi_mono
    (image_mono _ (image_mono _ sdiff_subset)) (Subset.refl _)
    (Magnetic.old_disjoint (truth_disjoint (ht.mono_right sdiff_subset)))

theorem magneticPrice_le (hx : 0 ≤ X) (hb : 0 < B) (hδ : 0 < δ)
    {u : Fin n → ℝ} (hu : u ∈ Stress.Fixed.Construction.Mesh.Height.Minimum.cube (Fin n)) (ha : ∀ j ∈ A, j.2.1 ⊆ g.center i)
    {b : ℝ} (hb' : 0 ≤ b) (w : g.Coordinates i → ℝ)
    (hw : ∀ z, w z ≤ b * (g.L / M / X))
    (hs : ∀ z, z.1.val ∉ g.center i → w z = 0) :
    (∫⁻ t in Set.Icc (0:ℝ) 1, (Problem.magneticPrice β g) X i u A w t) ≤
      ENNReal.ofReal (2*b) * (Problem.amount β g) X i.val u := by
  let D := (g.seen i.val u).toRight
  let P := g.P \ g.J
  have hp : P ⊆ g.W := sdiff_subset.trans g.P_local
  have hk := (Problem.prefix_kl (β := β) g) X hb hδ u ha
  dsimp only at hk
  unfold magneticPrice
  rw [lintegral_lintegral_swap ((Problem.hiddenPrice_meas (β := β) g) X i u A w).aemeasurable]
  refine le_trans ?_ (mul_le_mul_right hk _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun p => ?_
  exact g.mask_read hx hδ i hu (Budget.Trial.Magnetic.state β (Problem.μ β g) X g.W g.J D A p)
    (Budget.Trial.Magnetic.angleLaw β (Problem.μ β g) X g.W g.J D A p P) (Budget.Trial.Magnetic.refined β (Problem.μ β g) X g.W g.J D A p P)
    (Budget.Trial.Magnetic.refined_measurable ..) (Budget.Trial.Magnetic.mixture (β := β) (Problem.μ β g) X D A p hp).symm
    hb' w hw hs (Subset.refl _)

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell.Problem
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Shell

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics Filter
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report

variable {ν : Channel.State} {J : ℕ} {M α C κ : ℝ} {a : Budget.Plan.Reserve α J}

theorem replacement (ht : Current.BoundedTwist) (hM : 1 ≤ M)
    (hr : Budget.Plan.Reserve.shell a C (max 1 (M * (4*slidingConstant))) κ) :
    ∀ᶠ m : ℝ in atTop, ∀ (β : ℝ) (ν : Channel.State) [Coupling β] {n B p q : ℕ} {δ : ℝ} {hδ : 0 < δ}
      {g : Problem n M δ m B} {i : Fin n} (w : Draw β g hδ i ν a C p q 4), 0 < B →
      ∀ v ∈ Stress.Fixed.Construction.Mesh.Height.Minimum.cube (Fin n), w.t.Replaced w.U (Problem.μ β g) (boxSum ν B) g.W g.P
        (truth g.J ∪ (g.retained i v w.W).read) (g.active v w.W) w.W κ := by
  obtain ⟨z,hz⟩ := eventually_atTop.mp hr
  filter_upwards [eventually_ge_atTop z,eventually_ge_atTop M,
    bills ht] with m hm hm' he
  intro β ν _ n B p q δ hδ g i w hb v hv
  have hν := w.t.resolution.growth.free
  have ht := hν.boxSum_pos g.R
  have hs := Budget.Plan.Scale.precision_pos hν w.t.α w.t.resolution.inner (hb.trans_le g.unit_le)
  have hL := zero_lt_two.trans_le w.selected.large
  have hM' := zero_lt_one.trans_le hM
  have hdis := (g.cost_order hδ i).1.mono_right (w.ring.trans (g.ring_outer hδ i))
  have hu := (w.upper_rate hν hb hM'.le).trans
    (mul_le_mul_of_nonneg_right (le_max_right 1 _) (div_nonneg hs.le ht.le))
  exact hz _ (hm.trans w.selected_ratio) β ν (Λ := g.Λ) (V := g.W) (J₀ := g.J) (P := g.P)
    w.t (g.coreGap hδ i) g.σ (boxSum ν B) (M*g.L) (g.retained i v w.W) (g.active v w.W)
    w.mass w.alignment w.width (w.small.trans (Nat.cast_le.mpr g.unit_le))
    ((Problem.in_region (β := β) g) hb) g.contains (union_subset (union_subset g.jin w.room) g.P_local)
    hdis (g.retained_disjoint i v w.ring) (g.retained_fits i hv w.W) (g.active_fits i hv w.ring)
    (hν.boxSum_pos B) (hν.boxSum_mono g.unit_le)
    (mul_nonneg hM'.le hL.le) hu (he hM hm' β ν w hb v hv).2

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell
end
