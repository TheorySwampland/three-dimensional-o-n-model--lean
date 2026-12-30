module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset.Limit.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset.Limit.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Gram.Limit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Limit.Balance
import Mathlib.Tactic.Ring

/-! Approximate the ratio of thermal shares by a bounded magnetic reading
on the vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset.Limit

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time
open Equator.Plane.Bridge (Config)
open Equator.Contact.Outer.Multiply
open Planar.Recovery.Plane
open Hole (Reading)
open scoped Topology
open Light (Index mesh)
open Collar (Reads approximant approximant_apply eventually_fit mix mix_wave)
open Planar.Recovery.Plane.Arm.Product.Reset.Limit (norm_dominated share rule_share)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2} {β : ℕ → Length.Band}
    {S : LatticeFamily} {z a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Surface.Realization ρ β μ π G (fun i => Planar.Recovery.Strong.Mesh.field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (hβ : Reheat.Realization S β a z μ)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    (hi : Opening.Expands r) (hcorner : Guard.Corner) (hscr : Opening.Buffer.Screens)

include r hS hβ hu ht he hi hcorner hscr in
/-- A magnetic reading of the plane acts on the vacuum almost as the balance. -/
theorem balance_near {V : Ultrafilter Index} (hv : (V : Filter Index) ≤ mesh U)
    {X Y Y' : Set ℂ} (hoX : IsOpen X) (hbX : Bornology.IsBounded X)
    (hXY : Disjoint (closure X) (closure Y)) (hXY' : Disjoint (closure X) (closure Y'))
    (hZ : Bornology.IsBounded (X ∪ Y) ∨ Bornology.IsBounded (X ∪ Y)ᶜ)
    (hZ' : Bornology.IsBounded (X ∪ Y') ∨ Bornology.IsBounded (X ∪ Y')ᶜ)
    (hrX : Opening.Regular ρ β μ π G a X) (hrZ : Opening.Regular ρ β μ π G a (X ∪ Y))
    (hrZ' : Opening.Regular ρ β μ π G a (X ∪ Y')) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (b : ℕ → Reading) (f : Field 2 → ℝ), Reads ρ π G a U ∅ b f ∧
      ‖Law.op V (balance β a X Y Y') (balance_bound β a X Y Y') (Light.Ultra.vector V (Surface.state β)) -
        Magnetic.op V b (Light.Ultra.vector V (Surface.state β))‖ ≤ δ := by
  have hd : Disjoint X Y := hXY.mono subset_closure subset_closure
  have hd' : Disjoint X Y' := hXY'.mono subset_closure subset_closure
  have hδ' : 0 < δ / 4 := by positivity
  obtain ⟨I, _, u, s, f, g, C, hC, hf, hg, h₁⟩ := Collar.approximate r hS hβ hu ht he hi hcorner hscr hv
    hoX hbX hXY hd hZ hrX hrZ hδ'
  obtain ⟨I', _, u', s', f', g', C', hC', hf', hg', h₁'⟩ := Collar.approximate r hS hβ hu ht he hi hcorner hscr hv
    hoX hbX hXY' hd' hZ' hrX hrZ' hδ'
  obtain ⟨c, k, hc, hw⟩ := average r.mesh r.field fun j => Collar.Reads.multiply r.mesh r.field
    ((hf j).1.mono (Set.empty_subset _)) ((hg j).1.mono (Set.empty_subset _))
  obtain ⟨c', k', hc', hw'⟩ := average r.mesh r.field fun j => Collar.Reads.multiply r.mesh r.field
    ((hf' j).1.mono (Set.empty_subset _)) ((hg' j).1.mono (Set.empty_subset _))
  let n : ℝ := (Fintype.card I : ℝ) + 1
  let n' : ℝ := (Fintype.card I' : ℝ) + 1
  have hn₀ : 0 < n := by positivity
  have hn₀' : 0 < n' := by positivity
  have hrule := rule_share (mul_nonneg hC hn₀.le) (mul_nonneg hC' hn₀'.le) hδ'
  let b (i : ℕ) := mix (share (C * n) (C' * n') (δ / 4)) hrule.le_one (c i) (c' i)
  refine ⟨b, _, Collar.Reads.mix hrule r.mesh r.field hc hc', ?_⟩
  let E := (Surface.state β) - approximant β a X Y hd u s C
  let E' := (Surface.state β) - approximant β a X Y' hd' u' s' C'
  let D := Light.Ultra.act (Law.seq (balance β a X Y Y') (balance_bound β a X Y Y')) (Surface.state β) -
    Light.Ultra.act (Reading.multiplier b) (Surface.state β)
  have hD : Law.op V (balance β a X Y Y') (balance_bound β a X Y Y') (Light.Ultra.vector V (Surface.state β)) -
      Magnetic.op V b (Light.Ultra.vector V (Surface.state β)) = Light.Ultra.vector V D := by
    rw [Law.op, Magnetic.op, Light.Ultra.operator_vector, Light.Ultra.operator_vector, ← map_sub]
  rw [hD]
  rw [← map_sub] at h₁ h₁'
  have hlim := ((Light.Ultra.norm_vector V E).add (Light.Ultra.norm_vector V E')).add_const (δ / 4 * (1 + 1))
  refine (le_of_tendsto_of_tendsto (Light.Ultra.norm_vector V D) hlim ?_).trans
    (by linarith only [h₁, h₁'])
  filter_upwards [hv hw, hv hw', hv (eventually_fit U c), hv (eventually_fit U c')] with p hp hp' hs hs'
  rw [← Law.root_norm β a X Y hd p]
  nth_rw 2 [Law.root_norm β a X Y hd p]
  rw [← Law.root_norm β a X Y' hd' p]
  refine norm_dominated hδ'.le fun w => ?_
  have hDw : (D.val p).ofLp w =
      (((balance β a X Y Y' p w - (b p.1).wave p w) * √(Law.mass β p w) : ℝ) : ℂ) := by
    change (Law.row (balance β a X Y Y') p ((Surface.state β).val p) -
      Law.row (fun p => (b p.1).wave p) p ((Surface.state β).val p)).ofLp w = _
    rw [WithLp.ofLp_sub, Pi.sub_apply, Law.row_apply, Law.row_apply, ← sub_mul]
    push_cast
    rfl
  have hEw : (E.val p).ofLp w = ((√(Law.mass β p w) - C * n * (c p.1).wave p w *
      √(Law.reference β a X Y p w) : ℝ) : ℂ) := by
    change ((√(Law.mass β p w) : ℝ) : ℂ) - ((approximant β a X Y hd u s C).val p).ofLp w = _
    rw [approximant_apply, ← Complex.ofReal_sub, hp]
    simp only [Magnetic.wave_multiply]
    rw [mul_assoc C n, mul_div_cancel₀ _ hn₀.ne']
  have hEw' : (E'.val p).ofLp w = ((√(Law.mass β p w) - C' * n' * (c' p.1).wave p w *
      √(Law.reference β a X Y' p w) : ℝ) : ℂ) := by
    change ((√(Law.mass β p w) : ℝ) : ℂ) - ((approximant β a X Y' hd' u' s' C').val p).ofLp w = _
    rw [approximant_apply, ← Complex.ofReal_sub, hp']
    simp only [Magnetic.wave_multiply]
    rw [mul_assoc C' n', mul_div_cancel₀ _ hn₀'.ne']
  have hRw (Q : Set ℂ) (hQ : Disjoint X Q) : ‖((Law.root β a X Q hQ).val p).ofLp w‖ =
      √(Law.reference β a X Q p w) := by
    rw [Law.root_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [hDw, hEw, hEw', hRw, hRw, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    mix_wave _ _ _ _ hs hs', abs_sub_comm (√(Law.mass β p w)), abs_sub_comm (√(Law.mass β p w))]
  exact coordinate β a hd hd' hδ' p w _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset.Limit
end
