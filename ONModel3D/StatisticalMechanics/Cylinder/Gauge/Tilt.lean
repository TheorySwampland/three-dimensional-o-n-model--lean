module

public import ONModel3D.StatisticalMechanics.Cylinder.Gauge.Prism

/-! The homogeneous field preserves the transverse stabilizer of the selected axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Gauge

open Filter MeasureTheory Direction
open Cylinder.Frame
open Vacuum (turn orthogonal)
open Restriction (H)
open Character (haar)
open scoped InnerProductSpace Topology

variable {N L : ℕ+}

open Affinity (half)
open Cylinder.Periodic (T)
variable {C β : ℝ} {r R M n : ℕ} [NeZero n] {F : Layer N L × Layer N L → ℝ}

open PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open FixedCenter.Large (prismMap)
variable [NeZero M]

theorem north_row (h : H N) (v : SpinSpace N) : orthogonal h.val v 0 = v 0 := by
  change (h.val.val.mulVec (fun i => v i)) 0 = v 0
  simp [Matrix.mulVec, dotProduct, Restriction.row_zero]

theorem fixed_integral {T : Type} [AddCommGroup T] [Fintype T] (β : ℝ) (p : Site →+ T)
    (s : ℝ) (h : H N) (f : (T → Spin N) → ℝ) :
    (∫ σ, f (Bias.spin h.val σ) ∂(Activation.fieldLaw β p (0 : Fin N) s).toMeasure) =
      ∫ σ, f σ ∂(Activation.fieldLaw β p (0 : Fin N) s).toMeasure := by
  rw [Activation.integral_fieldLaw, Activation.integral_fieldLaw]
  congr 1
  have hh := Charge.integral_torusLaw_rotate β p (orthogonal h.val)
    (fun σ => f σ * Real.exp (s * Activation.total 0 σ))
  simp only [Shape.total_eq, Shape.torusMean_rotate, north_row] at hh
  simp only [Shape.total_eq]
  exact hh

theorem integral_tilt (hc : 0 ≤ C) (hF : Measurable F) (hb : ∀ z, ‖F z‖ ≤ C)
    (j : ℕ) (β s : ℝ) :
    (∫ σ, average F (Periodic.read j σ) ∂Bias.tilt N L β M s) =
      ∫ σ, test F (Periodic.read j σ) ∂Bias.tilt N L β M s := by
  let G (σ : T (M*L.val) L → Spin N) (h : H N) :=
    test F (pairTurn h.val (Periodic.read j σ))
  have hG : Measurable (Function.uncurry G) :=
    (measurable_test hF).comp (measurable_pairTurn (measurable_subtypeVal.comp measurable_snd)
      ((Periodic.continuous_read N L (M*L.val) j).measurable.comp measurable_fst))
  have hi : Integrable (Function.uncurry G) ((Bias.tilt N L β M s).prod (haar (H N))) :=
    Integrable.of_bound hG.aestronglyMeasurable C (ae_of_all _ fun _ => norm_test hc hb _)
  refine (integral_integral_swap hi).trans ?_
  have he (h : H N) : (∫ σ, G σ h ∂Bias.tilt N L β M s) =
      ∫ σ, test F (Periodic.read j σ) ∂Bias.tilt N L β M s :=
    fixed_integral β (prismMap (M*L.val) L.val) s h (fun σ => test F (Periodic.read j σ))
  simp only [he, integral_const, probReal_univ, one_smul]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Gauge
end
