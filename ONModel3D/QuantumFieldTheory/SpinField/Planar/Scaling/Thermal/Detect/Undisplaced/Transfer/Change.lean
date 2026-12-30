module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Transfer.Seminorm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Transfer.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Update
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Tested
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! A change of position and of cutoff read on a wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Chain.Table

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Chain Stress.Fixed.Construction.Mesh.Chain.Table

section

variable {β : ℝ}

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Posterior Matrix

variable {I K : Type} [Fintype I] [Fintype K] {x : I → Point 2} {y : K → Point 2}
    {ν : Grid.Law} {S : I × Fin 2 → Observable} {T : K × Fin 2 → Observable}
    {V : I → Chain.Label → Fin 2 → Observable} {W : K → Chain.Label → Fin 2 → Observable}
    {r : ℕ} {X : Observable} {E : ℝ}

theorem position_change_bound (e : Option K ≃ I) (J : Jet) (hν : Row β ν)
    (hy : ∀ j, y j = x (e (some j)))
    (hS : ∀ u, Measurable (S u)) (hV : ∀ i b j, Measurable (V i b j))
    (hT : ∀ u, Measurable (T u)) (hW : ∀ i b j, Measurable (W i b j))
    (hi : ∀ i b j, Integrable (V i b j) ν.toMeasure)
    (hj : ∀ i b j, Integrable (W i b j) ν.toMeasure)
    (hX : Integrable X ν.toMeasure)
    (he : (∫ σ, |X σ -
      (positionAverage x ν S V J σ - positionAverage y ν T W J σ)| ∂ν.toMeasure) ≤ E)
    {d : Option K → Chain.Label → ℝ}
    (hd : ∀ j b, wallReading β ν (scoreChange e ν S V T W j b) r ≤ d j b) :
    wallReading β ν X r ≤ E +
      ∑ j, ∑ b, |value (globalProbe (x (e j)) b) (J (x (e j)))| * d j b := by
  have ho := positionAverage_change_ae e J hy hS hV hT hW hi hj
  let a (z : Option K × Chain.Label) := value (globalProbe (x (e z.1)) z.2) (J (x (e z.1)))
  let F (z : Option K × Chain.Label) := scoreChange e ν S V T W z.1 z.2
  have hcost : (∫ σ, |X σ - (∑ z, a z • F z) σ| ∂ν.toMeasure) ≤ E := by
    refine le_trans (integral_congr_ae ?_).le he
    rw [Fintype.sum_prod_type]
    filter_upwards [ho] with σ hσ
    exact congrArg (fun t => |X σ - t|) hσ.symm
  have hc := (preservesWall_state hν r).weighted (F := F)
    (a := a) (e := fun z => d z.1 z.2) (L := Finset.univ) hX
    (fun z _ => scoreChange_integrable e hS hV hT hW hi hj z.1 z.2)
    (fun z _ => hd z.1 z.2) hcost
  rw [Fintype.sum_prod_type] at hc
  exact hc

/-- With the origin at the inserted position, its own score does not
contribute. Only translational derivatives at the old labels remain. -/
theorem position_change_centered (e : Option K ≃ I) (A : Tensor)
    (hν : Row β ν) (hz : x (e none) = 0)
    (hy : ∀ j, y j = x (e (some j)))
    (hS : ∀ u, Measurable (S u)) (hV : ∀ i b j, Measurable (V i b j))
    (hT : ∀ u, Measurable (T u)) (hW : ∀ i b j, Measurable (W i b j))
    (hi : ∀ i b j, Integrable (V i b j) ν.toMeasure)
    (hj : ∀ i b j, Integrable (W i b j) ν.toMeasure)
    (hX : Integrable X ν.toMeasure)
    (he : (∫ σ, |X σ -
      (positionAverage x ν S V (affineJet A) σ - positionAverage y ν T W (affineJet A) σ)| ∂ν.toMeasure) ≤ E)
    {d : K → Fin 3 → ℝ}
    (hd : ∀ j b, wallReading β ν (scoreChange e ν S V T W (some j) (0,b)) r ≤ d j b) :
    wallReading β ν X r ≤ E + ∑ j, ∑ b, |(A *ᵥ y j) b| * d j b := by
  let D := fun i b => wallReading β ν (scoreChange e ν S V T W i b) r
  have hh := position_change_bound e (affineJet A) hν hy hS hV hT hW hi hj hX he
    (d := D) (fun _ _ => le_rfl)
  simp only [sum_affine, Fintype.sum_option, hz, mulVec_zero, Pi.zero_apply, abs_zero,
    zero_mul, Finset.sum_const_zero, zero_add] at hh
  refine hh.trans (add_le_add le_rfl (Finset.sum_le_sum fun j _ =>
    Finset.sum_le_sum fun b _ => ?_))
  rw [hy]
  exact mul_le_mul_of_nonneg_left (hd j b) (abs_nonneg _)

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Chain.Table
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect

open Stress Stress.Fixed Stress.Fixed.Construction

section

variable {β : ℝ}

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

theorem PreservesWall.le_integral {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {r : ℕ} {X : Observable} (hw : PreservesWall β ν r) (hr : 0 < r)
    (hX : Measurable X) (hs : DependsOn X (box r : Set Site)) (hi : Integrable X ν.toMeasure) :
    wallReading β ν X r ≤ ∫ σ, |X σ| ∂ν.toMeasure := by
  obtain ⟨d, hd, he⟩ := hw.test hr hX hi hs
  rw [he]
  have ho := hi.mul_bdd hd.measurable.aestronglyMeasurable (c := 1)
    (.of_forall fun σ => by rw [Real.norm_eq_abs]; exact hd.unit σ)
  refine integral_mono ho hi.abs fun σ => ?_
  change X σ * d σ ≤ |X σ|
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hd.unit σ)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {r : ℕ} {X : Observable} {γ c C a D q M U : ℝ}

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root

section

variable {β : ℝ}

open Critical NonGaussian MeasureTheory ProbabilityTheory Filter

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Ω → Observable} {ν : ProbabilityMeasure (SpinConfiguration 2)} {r : ℕ}
    {γ c C a D q M U : ℝ}

theorem wallReading_integrable (hw : PreservesWall β ν r) (hr : 0 < r)
    (hF : Measurable (fun p : Ω × SpinConfiguration 2 => F p.1 p.2))
    (hi : Integrable (fun p : Ω × SpinConfiguration 2 => F p.1 p.2) (μ.prod ν.toMeasure))
    (hs : ∀ ω, DependsOn (F ω) (box r : Set Site)) :
    Integrable (fun ω => wallReading β ν (F ω) r) μ := by
  let k : Kernel (Ω × SpinConfiguration 2) (SpinConfiguration 2) :=
    (wallKernel β r).comap Prod.snd measurable_snd
  have hf : Measurable
      (fun x : (Ω × SpinConfiguration 2) × SpinConfiguration 2 => F x.1.1 x.2) :=
    hF.comp (measurable_fst.fst.prodMk measurable_snd)
  have hm : Measurable (fun p : Ω × SpinConfiguration 2 =>
      gibbsAverage β (box (r - 1)) (F p.1) p.2) :=
    (hf.stronglyMeasurable.integral_kernel_prod_right' (κ := k)).measurable
  have ho : Measurable (fun ω => wallReading β ν (F ω) r) :=
    (hm.abs.stronglyMeasurable.integral_prod_right' (ν := ν.toMeasure)).measurable
  refine hi.abs.integral_prod_left.mono' ho.aestronglyMeasurable ?_
  filter_upwards [hi.prod_right_ae] with ω hiω
  have hg : Measurable (F ω) := hF.comp (measurable_const.prodMk measurable_id)
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ wallReading β ν (F ω) r from
    integral_nonneg fun _ => abs_nonneg _)]
  exact hw.le_integral hr hg (hs ω) hiω

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root
end
