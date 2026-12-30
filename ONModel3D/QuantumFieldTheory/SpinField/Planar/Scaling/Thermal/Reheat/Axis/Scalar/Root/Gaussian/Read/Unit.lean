module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical.Box.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Weight
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral.Power
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Position
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Rotation.Point.Limit
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Volume.Envelope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The susceptibility of a cube of fixed physical size converges in the
magnetic unit of a realization. The limit is positive and depends only on
the limiting law and on the size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open QFTInfra.Foundation
open Collision (rounded rounded_dist tendsto_rounded)
open Equator.Rigid.Special.Pair.Physical.Box (clipped clipped_integral inside)
open Harmonic.Volume (major integrable_major off avoid)
open Length.Return (Active)
open Critical.Drop (axial)
open scoped Topology

variable {S : LatticeFamily} {Q : FieldLaw 2} {b : ℕ → Length.Band} {a z : ℕ → Spacing}
    {η c C : ℝ}

/-- The integral of the magnetic two-point function over a cube. -/
def boxMass (Q : FieldLaw 2) (t : ℝ) : ℝ := ∫ x in Metric.closedBall (0 : Point 2) t, kernel Q x

private theorem cell_zero (a : Spacing) : Collision.cell a 0 = 0 := by
  funext i
  simp [Collision.cell]

theorem box_limit (h : Realization S b a z Q) (hS : IsRawField S) (hg : Growth η c C)
    (hη : 0 < η) (hc : 0 < c) (hC : 0 < C) {r : ℕ → ℕ} {t : ℝ}
    (hr : Tendsto (fun i => (a i).val * r i) atTop (𝓝 t)) :
    Tendsto (fun i => (a i).val^3 * ((z i).val^2 * boxSum (XY.freeState (b i)) (r i))) atTop
      (𝓝 (boxMass Q t)) := by
  let F (i : ℕ) := clipped (XY.freeState (b i)) (fun _ => z i) (a i) (r i)
  let U := Metric.closedBall (0 : Point 2) t
  let g := U.indicator (kernel Q)
  obtain ⟨B,hB,hgrid⟩ := Integral.grid h hS hg hη hc hC
  obtain ⟨D,hD,hbox⟩ := h.boxBound hS
  have ha := Ratio.tendsto_atBot_of_vanishing h.fine
  have hbound : ∀ᶠ i in atTop, ∀ᵐ x, ‖F i x‖ ≤
      (Metric.ball (0 : Point 2) (t+2)).indicator (fun x => B * major 1 x) x := by
    filter_upwards [hgrid,hr.eventually_lt_const (lt_add_one t),
      Tendsto.eventually_le_const zero_lt_one h.fine] with i hi hr hu
    filter_upwards [off] with x hx
    by_cases hin : Collision.cell (a i) x ∈ box (r i)
    · have hm : x ∈ Metric.ball (0 : Point 2) (t+2) := by
        have h₁ := (inside.mp hin).trans_lt hr
        have h₂ := norm_le_norm_sub_add x (rounded (a i) x)
        rw [norm_sub_rev,← dist_eq_norm] at h₂
        rw [Metric.mem_ball,dist_zero_right]
        linarith only [h₂,h₁,(rounded_dist (a i) x).trans hu]
      rw [Set.indicator_of_mem hm]
      have h₁ := hi 0 x hx.symm
      have h₀ : 0 ≤ (z i).val^2 *
          twoPoint (XY.freeState (b i)) (Collision.cell (a i) x - Collision.cell (a i) 0) :=
        mul_nonneg (sq_nonneg _) ((Length.input (b i)).positive.twoPoint_nonneg _)
      simp only [F,clipped,ite_eq_left hin,Collision.grid]
      rw [Real.norm_of_nonneg h₀]
      refine h₁.trans_eq ?_
      simp only [Integral.edge,major,zero_sub,norm_neg,Real.rpow_neg (norm_nonneg _),Real.rpow_two,
        one_div]
    · simp only [F,clipped,ite_eq_right hin,norm_zero]
      refine Set.indicator_nonneg (fun y _ => ?_) x
      unfold major
      positivity
  have hint : Integrable ((Metric.ball (0 : Point 2) (t+2)).indicator fun x => B * major 1 x) :=
    (integrable_indicator_iff measurableSet_ball).mpr ((integrable_major 1 _).const_mul B)
  have hlim : ∀ᵐ x, Tendsto (fun i => F i x) atTop (𝓝 (g x)) := by
    filter_upwards [off,avoid t] with x hx hb
    have hx' := ((tendsto_rounded x).comp ha).norm
    rcases hb.lt_or_gt with hlt | hgt
    · have hm : x ∈ U := by rw [Metric.mem_closedBall,dist_zero_right]; exact hlt.le
      change Tendsto _ _ (𝓝 (U.indicator (kernel Q) x))
      rw [Set.indicator_of_mem hm]
      have hlim := (moving_limit hS h.fine hD hbox h.field hx
        (x := fun i => Collision.cell (a i) x) ((tendsto_rounded x).comp ha)).1
      refine hlim.congr' ?_
      filter_upwards [hx'.eventually_lt hr hlt] with i hi
      simp only [F,clipped,ite_eq_left (inside.mpr hi.le),Collision.grid,cell_zero,sub_zero]
      rfl
    · have hm : x ∉ U := by rw [Metric.mem_closedBall,dist_zero_right]; exact not_le.mpr hgt
      change Tendsto _ _ (𝓝 (U.indicator (kernel Q) x))
      rw [Set.indicator_of_notMem hm]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hr.eventually_lt hx' hgt] with i hi
      exact (ite_eq_right (mt inside.mp (not_le.mpr hi))).symm
  have hm := tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun i => (clipped_integral (XY.freeState (b i)) (fun _ => z i) (a i)
      (r i)).1.aestronglyMeasurable) hbound hint hlim
  rw [boxMass,← integral_indicator Metric.isClosed_closedBall.measurableSet]
  exact hm.congr fun i => (clipped_integral (XY.freeState (b i)) (fun _ => z i) (a i) (r i)).2

theorem boxMass_pos (hQ : Q ∈ family S) (hS : IsRawField S) (hg : Growth η c C)
    (hη : 0 < η) (hc : 0 < c) (hC : 0 < C) {t : ℝ} (ht : 0 < t) : 0 < boxMass Q t := by
  obtain ⟨b,a,z,h⟩ := hQ
  let r (i : ℕ) := ⌊t * (a i).val⁻¹⌋₊
  have hd : Tendsto (fun i => (a i).val⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨h.fine,Eventually.of_forall fun k => (a k).property⟩)
  have hr : Tendsto (fun i => (a i).val * r i) atTop (𝓝 t) := by
    refine ((tendsto_nat_floor_mul_div_atTop ht.le).comp hd).congr fun i => ?_
    simp only [Function.comp_apply,r,div_inv_eq_mul,mul_comm (a i).val]
  have hlim := box_limit h hS hg hη hc hC hr
  obtain ⟨D,hD,hbox⟩ := h.boxBound hS
  have hx : (Pi.single 0 (3*t) : Point 2) ≠ 0 := fun he =>
    (by positivity : 3*t ≠ 0) (by simpa using congrFun he 0)
  have hax := (moving_limit hS h.fine hD hbox h.field hx
    (x := fun i => Pi.single 0 ((3 * r i : ℕ) : ℤ)) (position_axis (y := fun i => 3 * r i) (by
      refine (hr.const_mul 3).congr fun i => ?_
      push_cast
      ring))).1
  have hpos : 0 < kernel Q (Pi.single 0 (3*t)) :=
    (h.strict hS hg hη hc hC).positive (3*t) (by positivity)
  have hlow := (hr.pow 3).mul hax
  refine lt_of_lt_of_le (mul_pos (pow_pos ht 3) hpos)
    (le_of_tendsto_of_tendsto' hlow hlim fun i => ?_)
  have hν := Active.band (b i)
  have hsum : (r i : ℝ)^3 * twoPoint (XY.freeState (b i)) (Pi.single 0 ((3 * r i : ℕ) : ℤ)) ≤
      boxSum (XY.freeState (b i)) (r i) := by
    have h₁ : ∀ x ∈ box (r i), twoPoint (XY.freeState (b i)) (Pi.single 0 ((3 * r i : ℕ) : ℤ)) ≤
        twoPoint (XY.freeState (b i)) x := fun x hx' =>
      hν.magnetic_order.axis_le (Charge.Cube.l1_le hx')
    have h₂ := Finset.card_nsmul_le_sum _ _ _ h₁
    rw [Pressure.box_card,nsmul_eq_mul] at h₂
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (hν.twoPoint_nonneg _)) h₂
    push_cast
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) (r i)]) 3
  have h₃ := mul_le_mul_of_nonneg_left hsum
    (mul_nonneg (pow_nonneg (a i).property.le 3) (sq_nonneg _) :
      0 ≤ (a i).val^3 * (z i).val^2)
  refine le_trans (le_of_eq ?_) (h₃.trans_eq (mul_assoc _ _ _))
  change ((a i).val * r i)^3 * ((z i).val^2 * twoPoint (XY.freeState (b i)) _) = _
  ring

/-- The normalization of the windows in the magnetic unit. -/
def unitMass (Q : FieldLaw 2) (t : ℝ) : ℝ := (Real.sqrt (t^3 * boxMass Q (2*t)))⁻¹

theorem conversion_limit (h : Realization S b a z Q) (hS : IsRawField S) (hg : Growth η c C)
    (hη : 0 < η) (hc : 0 < c) (hC : 0 < C) {ℓ : ℕ → ℝ} {t : ℝ} (ht : 0 < t)
    (hℓ : ∀ᶠ i in atTop, (a i).val * ℓ i = t) :
    Tendsto (fun i => Stress.Fixed.Construction.Mesh.Grid.normalization (XY.freeState (b i)) (ℓ i) /
      ((a i).val^3 * (z i).val)) atTop (𝓝 (unitMass Q t)) := by
  have hd : Tendsto (fun i => (a i).val⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨h.fine,Eventually.of_forall fun k => (a k).property⟩)
  have he : ∀ᶠ i in atTop, ℓ i = t * (a i).val⁻¹ := hℓ.mono fun i hi => by
    rw [← hi]
    have := (a i).property.ne'
    field_simp
  have hr : Tendsto (fun i => (a i).val * ((2 * ⌊ℓ i⌋₊ : ℕ) : ℝ)) atTop (𝓝 (2*t)) := by
    refine (((tendsto_nat_floor_mul_div_atTop ht.le).comp hd).const_mul 2).congr' ?_
    filter_upwards [he] with i hi
    simp only [Function.comp_apply,hi,div_inv_eq_mul]
    push_cast
    ring
  have hpos : 0 < t^3 * boxMass Q (2*t) :=
    mul_pos (pow_pos ht 3) (boxMass_pos ⟨b,a,z,h⟩ hS hg hη hc hC (by positivity))
  have hlim := (((box_limit h hS hg hη hc hC hr).const_mul (t^3)).sqrt.inv₀
    (Real.sqrt_pos.mpr hpos).ne')
  refine hlim.congr' ?_
  filter_upwards [hℓ] with i hi
  have ha := (a i).property
  have hz := (z i).property
  have hB (B : ℝ) : (Real.sqrt (t^3 * ((a i).val^3 * ((z i).val^2 * B))))⁻¹ =
      (Real.sqrt (ℓ i^3 * B))⁻¹ / ((a i).val^3 * (z i).val) := by
    rw [div_eq_mul_inv,← mul_inv,← hi]
    congr 1
    have hs : (a i).val^3 * (z i).val = Real.sqrt (((a i).val^3 * (z i).val)^2) :=
      (Real.sqrt_sq (mul_nonneg (pow_nonneg ha.le 3) hz.le)).symm
    rw [mul_comm (Real.sqrt _),hs,← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    ring
  exact hB _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read
end
