module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Window.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cell.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Kernel
import Mathlib.Tactic.Ring

/-! The continuous integration cell agrees almost everywhere
with the half-open nearest-site tile. This identity retains all
factors of both magnetic and lattice normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh Response
open Equator.Trace.Source.Local.Report.External
open Selection.Speed (spacing)
open OrderedPhase.Wick (axisDerivative)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative tsupport_axisDerivative_subset)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Mesh.Root (nearest shiftedCell measurableSet_shiftedCell measurable_nearest)
open Mesh.Root.Pulse.Cell (shifted_integral shifted_iff)
open scoped Topology ContDiff Convolution

variable {ν : Grid.Law} {z : Spacing → Spacing} {n r : ℕ}
    {f : RealTest} {h D : ℝ} {X : Observable} {i : Fin 3} {d : Fin 2}
variable {a b : Spacing} {x : Point 2}

theorem nearest_integral {g : Point 2 → ℝ} (hg : Integrable g)
    (σ : SpinConfiguration 2) (d : Fin 2) :
    (∫ y, g y * (σ (nearest y)).val d) =
      ∑' a : Site, (∫ t in Cell.cube, g (Grid.embed a + t)) * (σ a).val d := by
  let E := fun a => shiftedCell (Mesh.Root.embed a)
  have hu : (⋃ a, E a) = Set.univ := Set.eq_univ_of_forall fun y =>
    Set.mem_iUnion.mpr ⟨nearest y,shifted_iff.mpr rfl⟩
  have hd : Pairwise fun a b => Disjoint (E a) (E b) :=
    fun _ _ hab => Set.disjoint_left.mpr fun _ h₁ h₂ =>
      hab ((shifted_iff.mp h₁).symm.trans (shifted_iff.mp h₂))
  have hm : Measurable (fun y => (σ (nearest y)).val d) :=
    (measurable_of_countable (fun a => (σ a).val d)).comp measurable_nearest
  have hi := hg.mul_bdd hm.aestronglyMeasurable (c := 1)
    (.of_forall fun y => (PiLp.norm_apply_le _ d).trans_eq (norm_eq_of_mem_sphere _))
  have ht := hasSum_integral_iUnion (s := E) (fun _ => measurableSet_shiftedCell _) hd
    hi.integrableOn
  rw [hu,setIntegral_univ] at ht
  rw [← ht.tsum_eq]
  refine tsum_congr fun a => ?_
  rw [← shifted_integral g a,← integral_mul_const]
  exact setIntegral_congr_fun (measurableSet_shiftedCell _) fun y hy => by
    simp only [shifted_iff.mp hy]

theorem read_integral (z : Spacing → Spacing) (n : ℕ) (d : Fin 2)
    (hf : HasCompactSupport ⇑f) (σ : SpinConfiguration 2) :
    smoothed z n d f hf 0 σ =
      (mesh n).val^3 * ((z (mesh n)).val *
        ∫ y : Point 2, f ((mesh n).val • y) * (σ (nearest y)).val d) := by
  let b := mesh n
  have hi : Integrable (fun y : Point 2 => f (b.val • y)) :=
    (f.continuous.integrable_of_hasCompactSupport hf).comp_smul b.property.ne'
  rw [smoothed,Function.comp_apply,Smoothing.read_zero,Cell.signal,nearest_integral hi,
    ← tsum_mul_left,← tsum_mul_left]
  refine tsum_congr fun a => ?_
  rw [color_zero]
  have he : Cell.average f b.val (Stress.position b a) =
      ∫ t in Cell.cube, f (b.val • (Grid.embed a + t)) := by
    simp only [smul_add]
    rfl
  unfold b at he
  rw [he]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
