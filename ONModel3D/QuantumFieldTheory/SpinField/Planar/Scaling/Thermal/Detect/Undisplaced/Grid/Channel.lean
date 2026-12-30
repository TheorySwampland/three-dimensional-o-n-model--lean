module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Build
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Grid.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Posterior.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Signal.Box
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Channel

/-! The channels of a grid are controlled in every row and in every free cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Grid

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Grid

section

variable {β : ℝ}

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

open QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

private theorem mem_box_floor {x : Site} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hx : ‖x‖ ≤ ℓ) :
    x ∈ box ⌊ℓ⌋₊ := by
  rw [mem_box_norm, pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
  intro i
  have hi := (norm_le_pi_norm x i).trans hx
  rw [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast,
    Nat.cast_le, Nat.le_floor_iff hℓ]
  simpa only [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] using hi

namespace Window
open Stress.Fixed.Construction.Mesh.Grid.Window

variable (W : Window) {ν μ : Law} {r : ℕ} {k ℓ u : ℝ}

theorem variance_weight (hν : Row β ν)
    (hk : 4 ≤ k) (hℓ : 4 ≤ ℓ) (hu : u ≤ 2) (g : SpinGroup 3) (z : Point 2)
    (b : Option Posterior.Axis) (s : Finset Site) :
    Signal.variance ν s (W.weight ν k ℓ g u z b) ≤ 27 * W.price k ^ 2 := by
  classical
  let w := W.weight ν k ℓ g u z b
  let t := s.filter (fun x => w x ≠ 0)
  rw [variance_trim]
  rcases t.eq_empty_or_nonempty with ht | ⟨x₀, hx₀⟩
  · change Signal.variance ν t w ≤ _
    simp only [ht, Signal.variance, Finset.sum_empty]
    positivity
  have hn (x : Site) (hx : x ∈ t) : ‖embed x - z‖ ≤ ℓ / 2 :=
    W.weight_support hk hℓ (Finset.mem_filter.mp hx).2
  refine Signal.variance_le_of_box (x₀ := x₀) hν (by linarith : 1 ≤ ℓ)
    (W.price_pos (by linarith : 1 ≤ k)).le ?_ (fun x _ =>
      W.weight_le ν (by linarith) ℓ g hu z b x)
  intro x hx
  apply mem_box_floor (by linarith : 0 ≤ ℓ)
  rw [← norm_embed, embed_sub, ← sub_sub_sub_cancel_right (embed x) (embed x₀) z]
  exact (norm_sub_le _ _).trans ((add_le_add (hn x hx) (hn x₀ hx₀)).trans_eq (by ring))

theorem controlled_channel (hν : Row β ν)
    (hk : 4 ≤ k) (hℓ : 4 ≤ ℓ) (hu : u ≤ 2) (hμ : Input β ν r μ) (g : SpinGroup 3)
    (z : Point 2) (b : Option Posterior.Axis) (i : Fin 2) :
    Posterior.Controlled μ (Signal.rate (27 * W.price k ^ 2)) (max 2 (27 * W.price k ^ 2))
      (W.channel ν r k ℓ g u z b i) :=
  Posterior.controlled_field hν ((Window.variance_weight W) hν hk hℓ hu g z b _) (Finset.Subset.refl _)
    hμ i

end Window

end

section

variable {β : ℝ}

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

open QFTInfra.Foundation

attribute [instance] Marks.meas

namespace Net
open Stress.Fixed.Construction.Mesh.Grid.Net

variable (W : Window) (ν : Law) (H : Marks) (k : ℕ) (ℓ M : ℝ)

variable {ν k ℓ M}

theorem regular_table (hν : Row β ν) (hk : 4 ≤ (k : ℝ)) (hℓ : 4 ≤ ℓ)
    (M : ℝ) (ω : Public H) :
    Regular β ν (reach ℓ M) (Signal.rate (variancePrice W k)) (max 2 (variancePrice W k))
      (table W ν H k ℓ M ω) := by
  refine ⟨?_, fun u => Signal.field_dependsOn _ _ _, ?_, ?_⟩
  · simp only [table, origin, relative, show embed 0 = 0 by ext; simp [embed], smul_zero, turn_zero]
  · intro μ hμ u
    exact (Window.controlled_channel W) hν hk hℓ (H.range _ u.1).2 hμ _ _ _ _
  · intro i b j
    exact (Window.controlled_channel W) hν hk hℓ (H.range _ i).2 (Or.inl rfl) _ _ _ _

theorem valid_plan (hν : Row β ν)
    (hk : 4 ≤ (k : ℝ)) (hℓ : 4 ≤ ℓ) (hM : 1 ≤ M) :
    (Plan.Valid β (plan W ν H k ℓ M)) ν M (Signal.rate (variancePrice W k))
      (max 2 (variancePrice W k)) (capacity k) (reach ℓ M) := by
  have hk' : 1 ≤ (k : ℝ) := by linarith
  refine ⟨measurable_table _ _ _ _ _ _, regular_table W H hν hk hℓ M, ?_,
    channels hk' hM⟩
  refine ⟨(box (reach ℓ M)).card * (W.price k * normalization ν ℓ), fun ω u σ => ?_⟩
  exact W.channel_bound ν _ hk' ℓ _ (H.range ω.2.2 (show Index k M from u.1).val).2 _ _ _ σ

end Net

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Grid
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Chain.Variation

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Chain Stress.Fixed.Construction.Mesh.Chain.Variation

section

variable {β : ℝ}

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

open QFTInfra.Foundation

variable {ν μ : Grid.Law} {k ℓ u C D : ℝ} {r : ℕ} {f : C(Point 2, ℝ)}

theorem variance_sample (hν : Row β ν)
    (hk : 4 ≤ k) (hℓ : 4 ≤ ℓ) (hu : u ≤ 2) (hs : ∀ y, f y ≠ 0 → ‖y‖ ≤ 1)
    (hC : 0 ≤ C) (hb : ∀ y, |f y| ≤ C) (z : Point 2) (s : Finset Site) :
    Signal.variance ν s (fun x => cellForm ν k ℓ u z x f) ≤ sampleVariance k C := by
  classical
  let w := fun x => cellForm ν k ℓ u z x f
  let t := s.filter (fun x => w x ≠ 0)
  rw [Grid.variance_trim]
  rcases t.eq_empty_or_nonempty with ht | ⟨x₀, hx₀⟩
  · change Signal.variance ν t w ≤ _
    simp only [ht, Signal.variance, Finset.sum_empty, sampleVariance]
    positivity
  have hn (x : Site) (hx : x ∈ t) : ‖Grid.embed x - z‖ ≤ ℓ / 2 :=
    cellForm_support hk hℓ hs (Finset.mem_filter.mp hx).2
  refine Signal.variance_le_of_box (x₀ := x₀) hν (by linarith : 1 ≤ ℓ)
    (by positivity : 0 ≤ 2 * Real.sqrt (k ^ 3) * C) ?_
    (fun x _ => cellForm_bound ν k ℓ hu hb z x)
  intro x hx
  apply Grid.mem_box_floor (by linarith : 0 ≤ ℓ)
  rw [← Grid.norm_embed, Grid.embed_sub, ← sub_sub_sub_cancel_right (Grid.embed x) (Grid.embed x₀) z]
  exact (norm_sub_le _ _).trans ((add_le_add (hn x hx) (hn x₀ hx₀)).trans_eq (by ring))

theorem controlled_sample (hν : Row β ν)
    (hk : 4 ≤ k) (hℓ : 4 ≤ ℓ) (hu : u ≤ 2) (hμ : Grid.Input β ν r μ)
    (hs : ∀ y, f y ≠ 0 → ‖y‖ ≤ 1) (hC : 0 ≤ C) (hb : ∀ y, |f y| ≤ C)
    (z : Point 2) (i : Fin 2) :
    Posterior.Controlled μ (Signal.rate (sampleVariance k C)) (max 2 (sampleVariance k C))
      ⇑(Variation.sample ν r k ℓ u z i f) :=
  Posterior.controlled_field hν (variance_sample hν hk hℓ hu hs hC hb z (box r))
    (Finset.Subset.refl _) hμ i

theorem controlled_sample_div (hν : Row β ν)
    (hk : 4 ≤ k) (hℓ : 4 ≤ ℓ) (hu : u ≤ 2) (hμ : Grid.Input β ν r μ)
    (hs : ∀ y, f y ≠ 0 → ‖y‖ ≤ 1) (hC : 0 ≤ C) (hD : 0 < D)
    (hb : ∀ y, |f y| ≤ D * C) (z : Point 2) (i : Fin 2) :
    Posterior.Controlled μ (Signal.rate (sampleVariance k C)) (max 2 (sampleVariance k C))
      (fun σ => Variation.sample ν r k ℓ u z i f σ / D) := by
  have hs' (y) (hy : (D⁻¹ • f) y ≠ 0) : ‖y‖ ≤ 1 :=
    hs y (right_ne_zero_of_mul hy)
  have hb' (y) : |(D⁻¹ • f) y| ≤ C := by
    rw [ContinuousMap.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hD)]
    exact (inv_mul_le_iff₀ hD).mpr (hb y)
  have h := controlled_sample hν hk hℓ hu hμ hs' hC hb' z i
  rw [map_smul] at h
  simpa only [div_eq_inv_mul] using! h

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Chain.Variation
end
