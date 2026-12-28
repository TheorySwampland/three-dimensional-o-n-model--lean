module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Central

/-! Specialize the finite graph experiment to the central box and
its weakened annular couplings. The comparison uses the actual
conditional law of every internal bond. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open scoped Topology ComplexConjugate

open Delete
open Ring.Endpoint (spin continuous_spin angles)
open Ring.Lattice (graph coupling)
open Colour (Leg Placement)

variable {Λ : Finset Site} {b t : ℝ} {n : ℕ}

theorem coupling_nonneg (K R : ℕ) (hb : 0 ≤ b) : 0 ≤ coupling K R b :=
  fun _ => ite_nonneg hb NonGaussian.Threshold.betaChi_pos.le

theorem chance_spin (K R : ℕ) (hb : 0 ≤ b) (w : Table Λ) (z : Config ↥Λ) :
    chance (coupling K R b) w (spin Λ z) = likelihood (graph Λ K R hb) z w := by
  refine Finset.prod_congr rfl fun a _ => ?_
  obtain ⟨hx,hy⟩ := XY.Current.mem_internal.mp a.1.property
  have hc := coupling_nonneg K R hb a.1.val
  have he : Bond.opening (coupling K R b) a.2 a.1.val (spin Λ z) =
      1 - Real.exp (-(2 * max (interaction (graph Λ K R hb) z a) 0)) := by
    rw [Bond.opening, spin_coord z hx, spin_coord z hy, mul_assoc,
      mul_max_of_nonneg _ _ hc, mul_zero]
    rfl
  rw [he, sub_sub_cancel]

theorem integral_region (Λ : Finset Site) (K R : ℕ) (hb : 0 ≤ b)
    {F : SpinConfiguration 2 → ℝ} (hF : Continuous F) :
    (∫ σ, F σ ∂(region Λ K R hb).toMeasure) =
      ∫ z, F (spin Λ z) ∂(angles (graph Λ K R hb)).toMeasure :=
  integral_map (continuous_spin Λ).measurable.aemeasurable hF.aestronglyMeasurable

theorem unscaled (K R : ℕ) (hb : 0 ≤ b) (hi : sites t n ⊆ Λ) (ho : sites 1 n ⊆ Λ)
    (p : Placement t n) (q : Placement 1 n) :
    (∫ ω, (table Λ ⁻¹' (family Λ p q : Set (Table Λ))).indicator
       (fun a => ordinary p q a.1) ω
       ∂(Bond.law (coupling K R b) (region Λ K R hb)).toMeasure) ≤
      ∫ σ, charged p q σ ∂(region Λ K R hb).toMeasure := by
  rw [integral_table (coupling_nonneg K R hb) _ _ (continuous_ordinary p q),
    integral_region _ _ _ _ (continuous_charged p q)]
  have hc (w : Table Λ) : Continuous (fun σ => ordinary p q σ * chance (coupling K R b) w σ) :=
    (continuous_ordinary ..).mul (continuous_chance ..)
  simp_rw [fun w => integral_region Λ K R hb (hc w), chance_spin K R hb, ordinary_eq hi ho,
    charged_eq hi ho]
  exact law_bound (graph Λ K R hb) _ _ _ (safe K R hb hi ho p q)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth
end
