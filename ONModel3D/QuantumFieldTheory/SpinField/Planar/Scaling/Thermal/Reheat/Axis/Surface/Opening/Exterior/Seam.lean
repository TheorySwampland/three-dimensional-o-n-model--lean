module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Remote.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Seam.Endpoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Information costs for separated portions of a record. At an
endpoint the physical diameter is made small before taking the
microscopic limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Exterior.Seam

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length (Band)
open scoped Topology

open Equator.Arm.Opening.Guard (Flat mem_cube)
open Planar.Stress.Fixed.Gap.Report (Test)
open Recovery.Plane.Seam (gap inverse_mesh)
open Finset
open Guard (information swap successive)

variable (β : Band) {J K Q : Finset Site}
    {F : SpinConfiguration 2 → ℝ} {ε : ℝ}

theorem gap_of_cost (hd : Disjoint K Q)
    (hF : Test F 1) (hdep : DependsOn F (K : Set Site)) (h : information β J K Q ≤ ε/2) :
    gap (XY.freeState β) J (Q : Set Site) F ≤ ε := by
  have hGap := Remote.finite_gap β (J := J) hd hF hdep
  rw [Finset.coe_union] at hGap
  exact hGap.trans (by linarith only [h])

theorem add_record (J K P Q : Finset Site) :
    information β J K (P ∪ Q) = information β J K P + information β (J ∪ P) K Q := by
  rw [swap β J K (P ∪ Q),successive β J P Q K,swap β J P K,swap β (J ∪ P) Q K]

variable {l : Filter ℕ} {a : ℕ → Spacing} {B : ℕ → Band}

theorem ceil_mass (ha : Tendsto (fun i => (a i).val) l (𝓝 0))
    (hm : Tendsto (fun i => (a i).val⁻¹ * Thermal.m (B i)) l (𝓝 0))
    {b : ℝ} (hb : 0 < b) :
    Tendsto (fun i => (⌈b*(a i).val⁻¹⌉₊ : ℝ) * Thermal.m (B i)) l (𝓝 0) := by
  have h := hm.const_mul (b+1)
  rw [mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · exact .of_forall fun i => mul_nonneg (Nat.cast_nonneg _)
      (m_nonneg (Length.in_band (B i).property))
  filter_upwards [(inverse_mesh ha).eventually (eventually_ge_atTop (1:ℝ))] with i hi
  have h₁ : 1 ≤ (a i).val⁻¹ := hi
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (m_nonneg (Length.in_band (B i).property))
  rw [add_mul,one_mul]
  exact (Nat.ceil_lt_add_one (mul_nonneg hb.le (zero_le_one.trans h₁))).le.trans
    (add_le_add le_rfl h₁)

theorem endpoint_cost (hc : Guard.Corner)
    (ha : Tendsto (fun i => (a i).val) l (𝓝 0))
    (hmass : Tendsto (fun i => (a i).val⁻¹ * Thermal.m (B i)) l (𝓝 0))
    {d ε : ℝ} (hd : 0 < d) (hε : 0 < ε) :
    ∃ b > (0:ℝ), ∀ᶠ i in l, ∀ (J K P : Finset Site) (o : Site),
      Flat J → (∀ x ∈ P, (a i).val*‖x-o‖ ≤ b) →
      (∀ y ∈ K, d ≤ (a i).val*‖y-o‖) →
      information (B i) J K P ≤ ε := by
  obtain ⟨m,δ,hδ,hm⟩ := hc ε hε
  let b := d/(4*((m:ℝ)+1))
  have hb : 0 < b := by dsimp only [b]; positivity
  let n (i : ℕ) : ℕ := ⌈b*(a i).val⁻¹⌉₊
  have hn : Tendsto n l atTop := tendsto_nat_ceil_atTop.comp ((inverse_mesh ha).const_mul_atTop hb)
  refine ⟨b,hb,?_⟩
  filter_upwards [hn.eventually hm,ha.eventually_le_const hb,
    (ceil_mass ha hmass hb).eventually_le_const hδ] with i hi hi' hmass'
    J K P o hJ hP hK
  let A := (a i).val
  have hA : 0 < A := (a i).property
  have hl : b/A ≤ (n i:ℝ) := by
    rw [div_eq_mul_inv]
    exact Nat.le_ceil _
  have hu : A*(n i:ℝ) ≤ b+A := by
    have hh := (Nat.ceil_lt_add_one (show 0 ≤ b*(a i).val⁻¹ by positivity)).le
    have hh' := mul_le_mul_of_nonneg_left hh hA.le
    change A*(n i:ℝ) ≤ A*(b*A⁻¹+1) at hh'
    convert hh' using 1
    field_simp
  have hsmall : A*((m*n i:ℕ):ℝ) < d := by
    have hm' := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) m)
    have he : 4*((m:ℝ)+1)*b = d := by
      dsimp only [b]
      field_simp
    have ht := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hb.le
    push_cast
    nlinarith only [hm',he,hi',mul_le_mul_of_nonneg_left hi' (Nat.cast_nonneg (α := ℝ) m),ht,hb]
  rw [swap (B i) J K P]
  apply hi (B i) hmass' o J P K hJ
  · exact fun x hx => mem_cube.mpr (((le_div_iff₀' hA).mpr (hP x hx)).trans hl)
  · refine Finset.disjoint_left.mpr fun y hy hz => ?_
    have hh := mul_le_mul_of_nonneg_left (mem_cube.mp hz) hA.le
    exact hsmall.not_ge ((hK y hy).trans hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Exterior.Seam
end
