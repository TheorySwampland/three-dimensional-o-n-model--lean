module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Inside

/-! Uniform approximation in the local orbit gives cyclicity for a
moving collar. The approximating operators need no kernel or sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Split

open Cross.Plane (State)

variable {ι : Type*} {l : Filter ι} {d : ι → ℕ}
  (S : ∀ i, Mask (d i)) (hd : ∀ i, 1 ≤ d i) {w v : ι → State}

def Orbit (l : Filter ι) (S : ∀ i, Mask (d i)) (hd : ∀ i, 1 ≤ d i) (w v : ι → State) : Prop :=
  ∀ δ > (0:ℝ), ∃ C : ℝ, ∀ᶠ i in l, ∃ Y : Operator (S i),
    dist (v i) (C • (extension (hd i)).act (inside Y) (w i)) < δ

theorem cyclic (hp : Orbit l S hd w v) :
    Collar.Cyclic l (fun i => rim (S i) (hd i) (w i))
      (fun i => rim (S i) (hd i) (v i)) := by
  intro ε hε
  obtain ⟨C,hC⟩ := hp (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
  refine ⟨‖C‖,?_⟩
  filter_upwards [hC] with i hi
  obtain ⟨Y,he⟩ := hi
  let R := rim (S i) (hd i)
  let x := (extension (hd i)).act (inside Y) (w i)
  refine ⟨R (C • x),?_,?_⟩
  · change ‖R (v i) - R (C • x)‖^2 ≤ ε
    rw [← map_sub,LinearIsometry.norm_map,← dist_eq_norm]
    exact (pow_le_pow_left₀ dist_nonneg he.le 2).trans_eq (Real.sq_sqrt hε.le)
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul C (R x),pull_ae (hd i) Y (w i)] with p hx hy
  change R x p = Y.op p.2 (R (w i) p) at hy
  rw [hx,Pi.smul_apply,norm_smul,hy]
  exact mul_le_mul_of_nonneg_left (Y.short p.2 _) (norm_nonneg _)

theorem orbit_refl (w : ι → State) : Orbit l S hd w w := by
  intro δ hδ
  refine ⟨1,.of_forall fun i => ?_⟩
  let Y : Operator (S i) := ⟨fun _ => ContinuousLinearMap.id ℝ _,aestronglyMeasurable_const,
    fun _ => ContinuousLinearMap.norm_id_le⟩
  refine ⟨Y,?_⟩
  have he : (extension (hd i)).act (inside Y) (w i) = w i := by
    apply (rim (S i) (hd i)).injective
    apply Lp.ext
    exact pull_ae (hd i) Y (w i)
  rwa [he,one_smul,dist_self]

end Split

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
