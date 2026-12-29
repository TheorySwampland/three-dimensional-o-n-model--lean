module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kernel.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kernel.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Operator

/-! The signed matching inequality passes to the angular kernel of
the realizing thermal sequence. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kernel

open Critical Critical.Interaction Filter NonGaussian QFTInfra.Foundation QFTInfra.CFT
open StatisticalMechanics.PhaseDiagram
open Stress.Insertion.Radial.Buffer (mass mass_nonneg)
open Stress.Shear.Net.Quadrature (tile)
open Length.Return (Active)
open Uniqueness.Rank.Radial
open scoped Topology

variable {S : LatticeFamily} {b : ℕ → Length.Band} {a z : ℕ → Spacing}
    {Y : FieldLaw 2} {Δ : ℝ}

theorem estimate (h : Reheat.Realization S b a z Y) (hS : IsRawField S) (hs : Scales Y Δ) :
    Angular.Estimate (Reheat.componentKernel Y) Δ := by
  intro n q x w C hx hw hC hr
  let u i := tile (a i) ∘ x
  let p i j := w j * (mass Δ (x j) * (Real.sqrt 2 * (z i).val))
  let price i j k :=
    if q j = q k then 0 else p i j * p i k * twoPoint (XY.freeState (b i)) (u i j - u i k)
  have ht (j k) : Tendsto (fun i => price i j k) atTop (𝓝 (2 * Angular.slot Δ q x w j k)) := by
    by_cases he : q j = q k
    · simpa only [price, Angular.slot, he, ite_true, mul_zero] using tendsto_const_nhds
    have hn := hx.ne (show j ≠ k from fun h => he (congrArg q h))
    have hl := (edge_limit h hS hs hn).const_mul (w j * w k)
    simp only [Angular.slot, ite_eq_right he]
    rw [mul_left_comm (2:ℝ) (w j * w k)]
    refine hl.congr fun i => ?_
    simp only [price, ite_eq_right he, u, p, Function.comp_apply]
    rw [← neg_sub (tile (a i) (x j)) (tile (a i) (x k)), (Active.band (b i)).twoPoint_neg]
    ring
  have hu : ∀ᶠ i in atTop, ∀ j, (∑ k, price i j k) ≤ 2*C+1 := by
    refine eventually_all.mpr fun j => ?_
    refine (tendsto_finsetSum Finset.univ (fun k _ => ht j k)).eventually_le_const ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hr j) zero_le_two).trans_lt (lt_add_one _)
  refine le_of_tendsto ((reading_limit h hS q hx).const_mul (∏ j, w j)) ?_
  filter_upwards [hu] with i hi
  have hp (j : Fin n) : 0 ≤ p i j := mul_nonneg (hw j)
    (mul_nonneg (mass_nonneg ..) (mul_nonneg (Real.sqrt_nonneg _) (z i).property.le))
  have hl := Angular.lattice (Active.band (b i)) q (u i) hp
    (le_add_of_nonneg_left (show 0 ≤ 2*C by positivity)) hi
  simpa only [Fintype.card_fin, p, u, Finset.prod_mul_distrib, mul_assoc] using hl

theorem profile (h : Reheat.Realization S b a z Y) (hS : IsRawField S) (hs : Scales Y Δ)
    (g : Dose.Leg.Geometry (Reheat.componentKernel Y) Δ) (hd : 1/2 < Δ) :
    Angular.Profile (Reheat.componentKernel Y) Δ :=
  ⟨g, hd, estimate h hS hs⟩

open NonGaussian.Dipole (corr)
open Thermal.Infrared.Replica.Matching (charge)
open Dose.Neutral.Fourier (product)

theorem plain_scaled_limit (h : Reheat.Realization S b a z Y) (hS : IsRawField S)
    (hs : Scales Y Δ) (r : Spacing) {n : ℕ} (q : Fin n → Bool) {x : Config 2 n}
    (hx : Function.Injective x) :
    Tendsto (fun i => (Real.sqrt 2 * (scaledUnit Δ r (z i)).val)^n *
      corr (XY.freeState (b i)) (charge q (tile (scaledMesh r (a i)) ∘ x))) atTop
      (𝓝 (∑ l : Spin.Color n, (product q l).re * Reheat.componentKernel Y n l x)) :=
  plain_limit (Moving.scale h hS hs r) hS q hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kernel
