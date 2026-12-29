module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Exterior
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Limit.Average
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Limit.Ratio
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Action.Along
import Mathlib.Tactic.Ring

/-! Compare the resets of one hole for two choices of its far side. The
share of one amplitude in their sum keeps the vacuum physical. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset.Limit

open Critical Scaling Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Scaling.Equator.Loop.Time.Light.Wave (rest)
open Scaling.Equator.Plane.Bridge (Config)
open Light (Index Patch mesh)
open Light.Plane (nested nested_le origin)
open Scaling.Equator.Contact.Outer.Multiply
open Recovery.Plane.Contact.Interior (Expands)
open Collar (Reads approximant approximant_apply eventually_fit mix mix_wave)
open Hole (Reading)
open UniqueCFT.Entropy.Kosaki (complexVector)
open scoped Topology

/-- The share of the second amplitude. The two amplitudes condition the hole
on the rest of the plane without the first, or without the second, far side. -/
def balance (a : ℕ → Spacing) (X Y Y' : Set ℂ) : Law.FunctionSpace := fun p w =>
  Finite.v (Hole.Layer.law p) (Law.bits_le a X p) (Law.bits a Y' p) w /
    (Finite.v (Hole.Layer.law p) (Law.bits_le a X p) (Law.bits a Y p) w +
      Finite.v (Hole.Layer.law p) (Law.bits_le a X p) (Law.bits a Y' p) w)

theorem balance_bound (a : ℕ → Spacing) (X Y Y' : Set ℂ) (p : Index) (w : Law.Words p) :
    |balance a X Y Y' p w| ≤ 1 := by
  have h₁ := Finite.v_nonneg (Hole.Layer.law p) (Law.bits_le a X p) (Law.bits a Y p) w
  have h₂ := Finite.v_nonneg (Hole.Layer.law p) (Law.bits_le a X p) (Law.bits a Y' p) w
  rw [balance, abs_of_nonneg (div_nonneg h₂ (add_nonneg h₁ h₂))]
  exact div_le_one_of_le₀ (le_add_of_nonneg_left h₁) (add_nonneg h₁ h₂)

private theorem norm_dominated {ι : Type*} [Fintype ι] {D E F R T : EuclideanSpace ℂ ι} {η : ℝ}
    (hη : 0 ≤ η) (h : ∀ i, ‖D i‖ ≤ ‖E i‖ + ‖F i‖ + η * (‖R i‖ + ‖T i‖)) :
    ‖D‖ ≤ ‖E‖ + ‖F‖ + η * (‖R‖ + ‖T‖) := by
  let q (x : EuclideanSpace ℂ ι) : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i => ‖x i‖
  have hq (x : EuclideanSpace ℂ ι) : ‖q x‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp only [q, norm_norm]
  have hle : ‖q D‖ ≤ ‖q E + q F + η • (q R + q T)‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    have hi : 0 ≤ ‖E i‖ + ‖F i‖ + η * (‖R i‖ + ‖T i‖) := (norm_nonneg _).trans (h i)
    change ‖‖D i‖‖^2 ≤ ‖‖E i‖ + ‖F i‖ + η * (‖R i‖ + ‖T i‖)‖^2
    rw [norm_norm, Real.norm_eq_abs, abs_of_nonneg hi]
    exact pow_le_pow_left₀ (norm_nonneg _) (h i) 2
  rw [← hq D, ← hq E, ← hq F, ← hq R, ← hq T]
  refine hle.trans ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) ?_))
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hη]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hη

private theorem coordinate (a : ℕ → Spacing) {X Y Y' : Set ℂ} (hd : Disjoint X Y) (hd' : Disjoint X Y')
    {η : ℝ} (hη : 0 < η) (p : Index) (w : Law.Words p) (A B x y : ℝ) :
    |balance a X Y Y' p w - share A B η x y| * √(Law.mass p w) ≤
      |A * x * √(Law.reference a X Y p w) - √(Law.mass p w)| +
        |B * y * √(Law.reference a X Y' p w) - √(Law.mass p w)| +
          η * (√(Law.reference a X Y p w) + √(Law.reference a X Y' p w)) := by
  let μ := Hole.Layer.law p
  let m := √(UniqueCFT.Entropy.weight μ (rest (Law.bits a X p) w))
  have h₁ : √(Law.reference a X Y p w) = m * Finite.v μ (Law.bits_le a X p) (Law.bits a Y p) w :=
    Finite.sqrt_splitWeight μ (Law.bits_le a X p) (Law.bits_le a Y p) (Law.bits_disjoint a X Y p hd) w
  have h₂ : √(Law.reference a X Y' p w) = m * Finite.v μ (Law.bits_le a X p) (Law.bits a Y' p) w :=
    Finite.sqrt_splitWeight μ (Law.bits_le a X p) (Law.bits_le a Y' p) (Law.bits_disjoint a X Y' p hd') w
  rw [h₁, h₂]
  refine share_error hη (Finite.v_nonneg _ _ _ _) (Finite.v_nonneg _ _ _ _) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) fun h => ?_
  refine Real.sqrt_eq_zero_of_nonpos (?_ : Law.mass p w ≤ 0)
  exact (Hole.Entropy.weight_restrict_le μ Finset.sdiff_subset w).trans
    (Real.sqrt_eq_zero'.mp h)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2} {t : ℕ → ℝ}
    (r : Realization ρ ν.toMeasure μ π G (fun i => Strong.Mesh.field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹) (hi : Expands r)

include r hν hS ha hl hn hu ht he hi in
/-- A magnetic reading of the plane acts on the vacuum almost as the balance. -/
theorem balance_near {V : Ultrafilter Index} (hv : (V : Filter Index) ≤ mesh U)
    {X Y Y' : Set ℂ} (hoX : IsOpen X) (hbX : Bornology.IsBounded X)
    (hXY : Disjoint (closure X) (closure Y)) (hXY' : Disjoint (closure X) (closure Y'))
    (hZ : Bornology.IsBounded (X ∪ Y) ∨ Bornology.IsBounded (X ∪ Y)ᶜ)
    (hZ' : Bornology.IsBounded (X ∪ Y') ∨ Bornology.IsBounded (X ∪ Y')ᶜ)
    (hrX : Regular ρ ν μ π G a X) (hrZ : Regular ρ ν μ π G a (X ∪ Y))
    (hrZ' : Regular ρ ν μ π G a (X ∪ Y')) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (b : ℕ → Reading) (f : Field 2 → ℝ), Reads ρ π G a U ∅ b f ∧
      ‖Law.op V (balance a X Y Y') (balance_bound a X Y Y') (Light.Ultra.vector V Light.Wave.state) -
        Magnetic.op V b (Light.Ultra.vector V Light.Wave.state)‖ ≤ δ := by
  have hd : Disjoint X Y := hXY.mono subset_closure subset_closure
  have hd' : Disjoint X Y' := hXY'.mono subset_closure subset_closure
  have hδ' : 0 < δ / 4 := by positivity
  obtain ⟨I, _, u, s, f, g, C, hC, hf, hg, h₁⟩ := Collar.approximate r hν hS ha hl hn hu ht he hi hv
    hoX hbX hXY hd hZ hrX hrZ hδ'
  obtain ⟨I', _, u', s', f', g', C', hC', hf', hg', h₁'⟩ := Collar.approximate r hν hS ha hl hn hu ht he hi hv
    hoX hbX hXY' hd' hZ' hrX hrZ' hδ'
  obtain ⟨c, k, hc, hw⟩ := average r.mesh r.field fun j => Reads.multiply r.mesh r.field
    ((hf j).1.mono (Set.empty_subset _)) ((hg j).1.mono (Set.empty_subset _))
  obtain ⟨c', k', hc', hw'⟩ := average r.mesh r.field fun j => Reads.multiply r.mesh r.field
    ((hf' j).1.mono (Set.empty_subset _)) ((hg' j).1.mono (Set.empty_subset _))
  let n : ℝ := (Fintype.card I : ℝ) + 1
  let n' : ℝ := (Fintype.card I' : ℝ) + 1
  have hn₀ : 0 < n := by positivity
  have hn₀' : 0 < n' := by positivity
  have hrule := rule_share (mul_nonneg hC hn₀.le) (mul_nonneg hC' hn₀'.le) hδ'
  let b (i : ℕ) := mix (share (C * n) (C' * n') (δ / 4)) hrule.le_one (c i) (c' i)
  refine ⟨b, _, Reads.mix hrule r.mesh r.field hc hc', ?_⟩
  let E := Light.Wave.state - approximant a X Y hd u s C
  let E' := Light.Wave.state - approximant a X Y' hd' u' s' C'
  let D := Light.Ultra.act (Law.seq (balance a X Y Y') (balance_bound a X Y Y')) Light.Wave.state -
    Light.Ultra.act (Reading.multiplier b) Light.Wave.state
  have hD : Law.op V (balance a X Y Y') (balance_bound a X Y Y') (Light.Ultra.vector V Light.Wave.state) -
      Magnetic.op V b (Light.Ultra.vector V Light.Wave.state) = Light.Ultra.vector V D := by
    rw [Law.op, Magnetic.op, Light.Ultra.operator_vector, Light.Ultra.operator_vector, ← map_sub]
  rw [hD]
  rw [← map_sub] at h₁ h₁'
  have hlim := ((Light.Ultra.norm_vector V E).add (Light.Ultra.norm_vector V E')).add_const (δ / 4 * (1 + 1))
  refine (le_of_tendsto_of_tendsto (Light.Ultra.norm_vector V D) hlim ?_).trans
    (by linarith only [h₁, h₁'])
  filter_upwards [hv hw, hv hw', hv (eventually_fit U c), hv (eventually_fit U c')] with p hp hp' hs hs'
  rw [← Law.root_norm a X Y hd p]
  nth_rw 2 [Law.root_norm a X Y hd p]
  rw [← Law.root_norm a X Y' hd' p]
  refine norm_dominated hδ'.le fun w => ?_
  have hDw : (D.val p).ofLp w =
      (((balance a X Y Y' p w - (b p.1).wave p w) * √(Law.mass p w) : ℝ) : ℂ) := by
    change (Law.row (balance a X Y Y') p (Light.Wave.state.val p) -
      Law.row (fun p => (b p.1).wave p) p (Light.Wave.state.val p)).ofLp w = _
    rw [WithLp.ofLp_sub, Pi.sub_apply, Law.row_apply, Law.row_apply, ← sub_mul]
    push_cast
    rfl
  have hEw : (E.val p).ofLp w = ((√(Law.mass p w) - C * n * (c p.1).wave p w *
      √(Law.reference a X Y p w) : ℝ) : ℂ) := by
    change ((√(Law.mass p w) : ℝ) : ℂ) - ((approximant a X Y hd u s C).val p).ofLp w = _
    rw [approximant_apply, ← Complex.ofReal_sub, hp]
    simp only [Magnetic.wave_multiply]
    rw [mul_assoc C n, mul_div_cancel₀ _ hn₀.ne']
  have hEw' : (E'.val p).ofLp w = ((√(Law.mass p w) - C' * n' * (c' p.1).wave p w *
      √(Law.reference a X Y' p w) : ℝ) : ℂ) := by
    change ((√(Law.mass p w) : ℝ) : ℂ) - ((approximant a X Y' hd' u' s' C').val p).ofLp w = _
    rw [approximant_apply, ← Complex.ofReal_sub, hp']
    simp only [Magnetic.wave_multiply]
    rw [mul_assoc C' n', mul_div_cancel₀ _ hn₀'.ne']
  have hRw (Q : Set ℂ) (hQ : Disjoint X Q) : ‖((Law.root a X Q hQ).val p).ofLp w‖ =
      √(Law.reference a X Q p w) := by
    rw [Law.root_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [hDw, hEw, hEw', hRw, hRw, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    mix_wave _ _ _ _ hs hs', abs_sub_comm (√(Law.mass p w)), abs_sub_comm (√(Law.mass p w))]
  exact coordinate a hd hd' hδ' p w _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset.Limit
end
