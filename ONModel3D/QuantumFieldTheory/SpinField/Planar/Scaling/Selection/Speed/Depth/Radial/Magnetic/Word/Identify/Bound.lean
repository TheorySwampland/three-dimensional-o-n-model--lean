module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Identify.Probe
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Infinite
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cell
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The plain lattice word is measurable. At fixed lattice spacing and
bounded size its weighted value is bounded independently of its position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Identify

open Filter Network Critical NonGaussian
open QFTInfra.Foundation (Point Config radius)
open Equator.Rigid (Measured axialUnit normalizedKernel Growth)
open scoped Topology

variable {ν : Collision.State} {κ : Type*} {F : Flow.Frame κ} {β : ℝ}

theorem measurableSet_plain : MeasurableSet {w : Flow.Family | Flow.Plain w} := by
  refine MeasurableSpace.measurableSet_iInf.mpr fun n => ?_
  have h (i : Fin n) : MeasurableSet {x : Fin n → Flow.Item | (x i).marks = 0} :=
    (Flow.Item.measurable_marks.comp (measurable_pi_apply i)) (measurableSet_singleton 0)
  change MeasurableSet ((fun x : Fin n → Flow.Item => (⟨n,x⟩ : Flow.Family)) ⁻¹'
    {w : Flow.Family | Flow.Plain w})
  have he : ((fun x : Fin n → Flow.Item => (⟨n,x⟩ : Flow.Family)) ⁻¹'
      {w : Flow.Family | Flow.Plain w}) = ⋂ i, {x | (x i).marks = 0} := by
    ext x
    simp only [Set.mem_iInter]
    rfl
  rw [he]
  exact .iInter h

theorem measurable_unit (hν : IsFreeBoundaryState betaChi ν) (a : Spacing) :
    Measurable fun r : Spacing => (axialUnit hν (leg_mesh a r)).val := by
  have hm : Measurable fun r : Spacing => meshRadius (leg_mesh a r) :=
    measurable_const.max (measurable_subtypeVal.inv.mul_const a.val).inv.nat_floor
  exact (measurable_from_nat (f := fun n => (Real.sqrt (Threshold.axial ν n / 2))⁻¹)).comp hm

theorem measurable_lattice (hν : IsFreeBoundaryState betaChi ν) (a : Spacing) :
    Measurable (lattice hν a) := by
  refine Flow.measurable_family fun n => ?_
  have hc : Measurable fun x : Fin n → Flow.Item => fun i => (x i).pin.2.2 :=
    measurable_pi_iff.mpr fun i => (Flow.Item.measurable_pin.comp (measurable_pi_apply i)).snd.snd
  have hs : Measurable fun x : Fin n → Flow.Item => fun i => Collision.cell a (x i).center :=
    measurable_pi_iff.mpr fun i =>
      (Collision.measurable_cell a).comp (Flow.Item.measurable_center.comp (measurable_pi_apply i))
  have hu : Measurable fun x : Fin n → Flow.Item =>
      ∏ i, (axialUnit hν (leg_mesh a (x i).pin.2.1)).val :=
    Finset.measurable_prod _ fun i _ =>
      (measurable_unit hν a).comp (Flow.Item.measurable_pin.comp (measurable_pi_apply i)).snd.fst
  exact hu.mul ((measurable_of_countable
    (fun q : (Fin n → Fin 2) × (Fin n → Site) => spinMoment ν q.1 q.2)).comp (hc.prodMk hs))

theorem unit_bound (hν : IsFreeBoundaryState betaChi ν) (a : Spacing) (b : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ r : Spacing, r.val ≤ b → ‖(axialUnit hν (leg_mesh a r)).val‖ ≤ K := by
  let N := max 1 ⌊b*a.val⁻¹⌋₊
  let f := fun n => ‖(Real.sqrt (Threshold.axial ν n / 2))⁻¹‖
  obtain ⟨K,hK⟩ := ((Set.finite_Iic N).image f).bddAbove
  refine ⟨max 1 K,le_max_left _ _,fun r hr => le_trans ?_ (le_max_right _ _)⟩
  refine hK ⟨meshRadius (leg_mesh a r),?_,rfl⟩
  change max 1 ⌊(r.val⁻¹ * a.val)⁻¹⌋₊ ≤ N
  rw [mul_inv,inv_inv]
  exact max_le_max le_rfl (Nat.floor_mono (mul_le_mul_of_nonneg_right hr (inv_pos.mpr a.property).le))

theorem length_le (t : F.Tone) : (t.val.val.1 : ℝ) ≤ F.size t := by
  let x := t.val.val.2
  have hg : 0 ≤ Flow.gaps x (Flow.breadth F.ratio.val x) := Volume.nonneg _ _ _
  have hc : (0 : ℝ) ≤ Flow.count x := Nat.cast_nonneg _
  change _ ≤ Flow.expense F.ratio.val x
  rw [Flow.expense,Fintype.card_fin]
  linarith only [mul_nonneg (Flow.gapRate_pos F.ratio.val).le hg,hc]

theorem plain_bound (hν : IsFreeBoundaryState betaChi ν) (F : Flow.Frame κ)
    (hβ : 0 ≤ β) (a : Spacing) (L : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : F.Tone, F.size t ≤ L → Flow.Plain t.val.val →
      ‖lattice hν a t.val.val / Flow.load F.ratio.val F.cost β t.val.val‖ ≤ K := by
  obtain ⟨K,hK,hK'⟩ := unit_bound hν a F.period
  let c := max 1 (K/F.cost)
  have hc : 1 ≤ c := le_max_left _ _
  refine ⟨c^⌈L⌉₊,pow_nonneg (zero_le_one.trans hc) _,fun t ht hp => ?_⟩
  let w := t.val.val
  have hn : w.1 ≤ ⌈L⌉₊ := Nat.cast_le.mp (((length_le t).trans ht).trans (Nat.le_ceil L))
  have he (i : Fin w.1) : (w.2 i).pin.2.1.val ≤ F.period := by
    have h : (w.2 i).pin.2.1.val = (w.2 i).first := by cases w.2 i <;> rfl
    rw [h]
    exact ((Flow.Item.first_le (one_le_pow₀ F.period_gt.le) _).trans
      (Flow.last_le_breadth F.ratio.val w.2 i)).trans t.val.property.2.2.le
  have hw : ‖lattice hν a w‖ ≤ K^w.1 := by
    rw [lattice,norm_mul,norm_prod]
    refine (mul_le_of_le_one_right (by positivity) (norm_spinMoment_le ν _ _)).trans ?_
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      (Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => norm_nonneg _)
        (fun i _ => hK' _ (he i)))
  have hm : Flow.count w.2 = 0 := Finset.sum_eq_zero fun i _ => hp i
  have hd : F.cost^w.1 ≤ Flow.load F.ratio.val F.cost β w := by
    rw [Flow.load,hm,pow_zero,mul_one]
    exact le_mul_of_one_le_right (pow_nonneg F.cost_pos.le _)
      (Real.one_le_exp (mul_nonneg hβ (F.size_nonneg t)))
  rw [norm_div,Real.norm_of_nonneg (Flow.load_pos F.ratio.property F.cost_pos _ _).le]
  refine (div_le_div₀ (pow_nonneg (zero_le_one.trans hK) _) hw (pow_pos F.cost_pos _) hd).trans ?_
  rw [← div_pow]
  exact (pow_le_pow_left₀ (div_nonneg (zero_le_one.trans hK) F.cost_pos.le)
    (le_max_right _ _) _).trans (pow_le_pow_right₀ hc hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Identify
end
