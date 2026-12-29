module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Update.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Update.Flip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Total

/-! The two scalar readings in the dyadic approximation are the
actual marginal plans of the paired grid. We separate the clipping
and zeroth order terms from the change of anchor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root
open QFTInfra.LatticeMaximalCorrelation (incr)
open Displacement (remainder)

local notation "Ω" => SpinConfiguration 2

def window (d : Design) := Grid.Window.standard d.k d.hk

theorem window_even (d : Design) : Function.Even d.window.value :=
  Grid.Window.standard_even d.k d.hk

structure Pair (d : Design) (a : Spacing) (j : ℕ) (N : Nets) : Prop where
  count : N.k = d.k
  height : N.D = d.height
  scales : N.Scheduled (schedule a) d.A (level a j) (level a (j+1))

theorem has_pair (d : Design) {a : ℕ → Spacing} (ha : Vanishing a) (j : ℕ) :
    ∀ᶠ k in atTop, ∃ N, d.Pair (a k) j N := by
  filter_upwards [(span_large ha j).eventually_ge_atTop (4 * d.k),
    (span_large ha (j+1)).eventually_ge_atTop (4 * d.k)] with k hn hm
  rw [← length_at] at hn hm
  obtain ⟨N,hk,hd,hN⟩ := Nets.scheduled_exists d.k d.hk d.height
    (adjacent (a k) j) d.hA hn hm
  exact ⟨N,hk,hd,hN⟩

def correction (d : Design) (N : Nets) (b : Length.Band) (j : ℕ) (c : Part) :=
  N.clipping d.window (XY.freeState b) c true (d.trim (j+1)) -
  N.clipping d.window (XY.freeState b) c false (d.trim j)

def increment (d : Design) (N : Nets) (b : Length.Band) (c : Part) :=
  N.difference d.window (XY.freeState b) c

namespace Pair

variable {d : Design} {a : Spacing} {j : ℕ} {N : Nets}
    (h : d.Pair a j N) (b : Length.Band) (c : Part)

include h

theorem extent_eq : d.extent a j = 3 * (2 * N.reach) := by
  rw [extent,h.scales.reach_eq]
  omega

theorem reach_pos : 0 < N.reach := by
  have ht := d.extent_one a j
  rw [h.extent_eq] at ht
  omega

theorem coarse_eq : d.raw b a j c =
    N.scalar d.window (XY.freeState b) c false (d.trim j) := by
  rw [Nets.scalar,h.count,h.height,h.scales.coarse,length_at]
  rfl

theorem fine_eq : d.raw b a (j+1) c =
    N.scalar d.window (XY.freeState b) c true (d.trim (j+1)) := by
  rw [Nets.scalar,h.count,h.height,h.scales.fine,length_at]
  rfl

theorem split : d.raw b a (j+1) c - d.raw b a j c =
    d.correction N b j c + shiftSum (2 * N.reach) (d.increment N b c) := by
  rw [h.fine_eq b c,h.coarse_eq b c,increment,
    ← Gaussian.Update.reroot N d.window b h.scales.comparable c (by omega : N.reach ≤ 2*N.reach)]
  unfold correction Nets.clipping
  abel

theorem expand :
    let r := 2 * N.reach
    let V := d.increment N b c
    d.raw b a (j+1) c - d.raw b a j c =
      (d.correction N b j c + total r V) +
        (∑ i : Fin 3, incr (Displacement.step i) (first r V i)) +
        ∑ u ∈ box r, remainder u (V u) := by
  dsimp only
  rw [h.split b c,Displacement.decompose]
  simp only [add_assoc]

theorem local_increment (u : Site) :
    let V := d.increment N b c u
    Continuous V ∧ DependsOn V (box (2*N.reach) : Set Site) ∧
      (∫ σ, V σ ∂(XY.freeState b).toMeasure) = 0 :=
  Gaussian.Update.difference_local N d.window b h.scales.comparable c le_rfl u

omit h in
theorem reflected (u : Site) (σ : Ω) :
    d.increment N b c (-u) (σ ∘ Neg.neg) = d.increment N b c u σ :=
  Gaussian.Update.difference_reflect N d.window b c d.window_even u σ

end Pair

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design
end
