module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Meeting
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Retained
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Layer.Window
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Layer.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Residue.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Density.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Residue.Density
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Separation by exact spins in a finite window, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Shell

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open Critical NonGaussian White
open LayerBridge.Surface (InRegion Updates updates_iff)
open LayerBridge.Exterior (read continuous_read)
open Stress.Fixed.Construction.Displacement.Report

variable {ν : Channel.State} {X : ℝ} {U V J P Q : Finset Site}

theorem Problem.in_region {n B : ℕ} {M δ m : ℝ} (g : Problem n M δ m B)
    (hB : 0 < B) : LayerBridge.Surface.InRegion β g.W (Problem.μ β g) := by
  have he : neighborhood g.W ⊆ move g.y (box (20 * B)) :=
    (neighbor_ball g.y (7 * B)).trans
      (map_subset_map.mpr ((monotone_nat_of_le_succ PhaseDiagram.Pressure.box_succ) (by omega)))
  intro D hD
  apply LayerBridge.Surface.updates_iff.mpr
  exact integral_resample_of_interior β ((Layer.Ramp.neighbors hD).trans he) 0 g.σ

theorem factor (hν : LayerBridge.Surface.InRegion β U ν) (hv : V ⊆ U) (hj : J ⊆ V)
    (h : neighborhood (V \ J) ⊆ V) (τ : Channel.Field) :
    Budget.actual β ν V τ = Budget.actual β ν J τ * Displacement.Report.Layer.density β (V \ J) τ := by
  have hc : Continuous fun σ => conditionalDensity β J σ (LayerBridge.Exterior.read J τ) :=
    (continuous_conditionalDensity 2 J).comp
      ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  unfold Budget.actual
  rw [windowDensity_apply, windowDensity_apply, (hν V hv).integral
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _)), ← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ fun σ => Displacement.Report.Layer.Ramp.factor hj h σ τ)

theorem spin_entropy (hν : LayerBridge.Surface.InRegion β U ν) (X : ℝ) (hv : V ⊆ U) :
    Shell.H ν X U (truth V) = Displacement.Report.Layer.marginalEntropy β ν V := by
  have he : ∑ i ∈ truth V, White.charge ν X i = 0 := by
    apply sum_eq_zero
    intro i hi
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    rfl
  have hb (p : Sample) : White.density β ν X V V ∅ p = Budget.actual β ν V p.1 := by
    have hf (η : Pattern 2 ∅) : fillRegion ∅ p.1 η = p.1 := by
      funext i
      simp [fillRegion]
    rw [White.density, Finset.sdiff_self]
    simp only [White.weight, sum_empty, Real.exp_zero, mul_one,
      White.fill, hf, integral_const, probReal_univ, one_smul]
  have hc := White.cost_eq X (hν V hv).window (Subset.refl V) (D := ∅) (by simp)
  simp only [labels, image_empty, union_empty, hb] at hc
  rw [H_of_subset ν X (by rwa [sites_truth]), White.H, he, zero_sub, hc,
    spin_integral X ν (Budget.continuous_actual (β := β) ν V).measurable.log]
  rfl

theorem entropy (hν : LayerBridge.Surface.InRegion β U ν) (hv : V ⊆ U) (hj : J ⊆ V)
    (h : neighborhood (V \ J) ⊆ V) :
    Displacement.Report.Layer.marginalEntropy β ν V = Displacement.Report.Layer.marginalEntropy β ν J + Displacement.Report.Layer.E β ν (V \ J) := by
  change -(∫ σ, Real.log (Budget.actual β ν V σ) ∂ν.toMeasure) =
    -(∫ σ, Real.log (Budget.actual β ν J σ) ∂ν.toMeasure) + _
  rw [Displacement.Report.Layer.E, ← neg_add, ← integral_add (Budget.log_integrable (β := β) ν J)
    ((Displacement.Report.Layer.continuous_log_density (β := β) _).integrable_of_hasCompactSupport (.of_compactSpace _))]
  refine congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun σ => ?_))
  dsimp only
  rw [factor hν hv hj h, Real.log_mul (Budget.positive (β := β) _ _ _).ne' (Displacement.Report.Layer.density_pos _ _).ne']

theorem cut (hν : LayerBridge.Surface.InRegion β U ν) (X : ℝ) (hv : V ⊆ U) (hj : J ⊆ U)
    (hu : Q ⊆ U) (hq : Disjoint V Q) (hn : neighborhood V ⊆ J ∪ V) :
    cmi (Shell.H ν X U) (truth V) (truth J) (truth Q) = 0 := by
  have e (K : Finset Site) (h : J ⊆ K) (hk : K ⊆ U) :
      Displacement.Report.Layer.marginalEntropy β ν (K ∪ V) =
        Displacement.Report.Layer.marginalEntropy β ν K + Displacement.Report.Layer.E β ν (V \ K) := by
    have sub : (K ∪ V) \ K ⊆ V := (union_sdiff_left K V).subset.trans sdiff_subset
    rw [entropy hν (union_subset hk hv) subset_union_left
      ((Layer.Ramp.neighbors sub).trans (hn.trans (union_subset_union h (Subset.refl _)))),
      union_sdiff_left]
  have he : V \ (J ∪ Q) = V \ J := by
    ext i
    have hi : i ∈ V → i ∉ Q := fun h => disjoint_left.mp hq h
    simp only [mem_sdiff, mem_union]
    tauto
  rw [cmi, ← truth_union V J, ← truth_union J Q, ← truth_union, union_comm V J,
    show J ∪ V ∪ Q = J ∪ Q ∪ V by ac_rfl, spin_entropy hν X (union_subset hj hv),
    spin_entropy hν X (union_subset hj hu), spin_entropy hν X hj,
    spin_entropy hν X (union_subset (union_subset hj hu) hv),
    e J (Subset.refl _) hj, e (J ∪ Q) subset_union_left (union_subset hj hu), he]
  ring

theorem through (hν : ResamplesWindow β U ν) (X : ℝ) {A B D : Finset Label}
    (hd : Disjoint P V) (ha : sites A ⊆ V) (hb : sites B ⊆ V) :
    cmi (Shell.H ν X U) (truth P) (D ∪ A) B ≤ cmi (Shell.H ν X U) (truth P) D (truth V) := by
  have hs : Disjoint (truth P) A := by
    apply disjoint_left.mpr
    intro x hx hy
    exact disjoint_left.mp hd ((sites_truth P).subset (mem_image_of_mem _ hx))
      (ha (mem_image_of_mem _ hy))
  apply process (submodular hν X) (truth_disjoint hd) hs
  apply private_channels hν X
  rw [sites_union]
  exact fun i hi => mem_union_right _ ((mem_truth _ _).mpr (union_subset ha hb hi))

/-- An arbitrary finite record of sitewise white readings and exact
spins may be present on either side of the separating set. -/
theorem frozen (hν : LayerBridge.Surface.InRegion β U ν) (X : ℝ) (hv : V ⊆ U) (hj : J ⊆ U)
    (hp : P ⊆ V) (hu : Q ⊆ U) (hq : Disjoint V Q) (hn : neighborhood V ⊆ J ∪ V)
    {D : Finset Label} (hd : sites D ⊆ U) :
    cmi (Shell.H ν X U) (truth P) (truth J ∪ D) (truth Q) ≤ 0 := by
  let L := Shell.restrict V D
  let R := D \ L
  have hl : sites L ⊆ V := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hj).2
  have hr : sites R ⊆ U \ V := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    obtain ⟨ha, hb⟩ := mem_sdiff.mp hj
    exact mem_sdiff.mpr ⟨hd (mem_image_of_mem _ ha), fun h => hb (mem_filter.mpr ⟨ha,h⟩)⟩
  have he : D = R ∪ L := (sdiff_union_of_subset (filter_subset _ D)).symm
  have hw := (hν U (Subset.refl _)).window
  have hq' : sites (truth Q) ⊆ U \ V := by
    rw [sites_truth]
    exact fun _ hi => mem_sdiff.mpr ⟨hu hi, disjoint_right.mp hq hi⟩
  rw [cmi_symm, he, ← union_assoc]
  apply (through hw X hq.symm hl (by rwa [sites_truth])).trans
  rw [cmi_symm]
  apply (through hw X disjoint_sdiff hr hq').trans
  exact (cut hν X hv hj sdiff_subset disjoint_sdiff hn).le

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open Critical NonGaussian White
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open scoped ENNReal
open Stress.Fixed.Construction.Displacement.Report

variable {μ : Channel.State} {X : ℝ} {U : Finset Site} {L R E : Finset Label}

namespace Problem
open Scaling.Equator.Window.Ramp.Shell.Problem

variable {n B : ℕ} {M δ m : ℝ} (g : Problem n M δ m B)

theorem cross_eq (X : ℝ) (i : Fin n) (u : Fin n → ℝ) {L R : Panel} {A : Finset Site}
    (hl : L.support ⊆ g.W) (hr : R.support ⊆ g.W) (ha : A ⊆ g.W) :
    (Problem.cross β g) X i u A L R =
      cmi (White.H (Problem.μ β g) X) L.read (labels (g.J ∪ A) (g.seen (i.val + 1) u).toRight) R.read := by
  let D := g.seen (i.val + 1) u
  have he : sites (D ∪ truth A) ⊆ g.W := by
    rw [sites_union, sites_truth]
    exact union_subset (g.seen_local _ _) ha
  have hh : D ∪ truth A = labels (g.J ∪ A) D.toRight := by
    have hk := labels_eq D
    rw [show D.toLeft = g.J from g.seen_truth _ _, labels] at hk
    rw [labels, truth_union, show truth g.J ∪ truth A ∪ D.toRight.image Sum.inr =
      truth g.J ∪ D.toRight.image Sum.inr ∪ truth A by ac_rfl, hk]
  rw [cross, cmi_eq (Problem.μ β g) X (by rwa [sites_read]) he (by rwa [sites_read]), hh]

end Problem

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell.Problem

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Shell Scaling.Equator.Window.Ramp.Shell.Problem

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open scoped Classical
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)

variable {n B : ℕ} {M δ m : ℝ}
    (g : Problem n M δ m B) (i : Fin n) {u : Fin n → ℝ} {W : Finset Site}

theorem budget_eq (X : ℝ) (u : Fin n → ℝ) (W : Finset Site) :
    (Problem.budget β g) X i u W = cmi (H (Problem.μ β g) X g.W) (truth g.P)
        (truth g.J ∪ (g.retained i u W).read) (truth W) := by
  rw [budget,g.retained_read]

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell.Problem
end
