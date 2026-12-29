module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Exterior.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Finite.Atom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Sector
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Compact magnetic tests read a box of fixed physical size. Plane
windows with the same lattice scaling fit the physical vacuum sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Embedding.Local

open Critical Scaling Filter MeasureTheory Set Metric StatisticalMechanics
open QFTInfra.Foundation (Point)
open Strong.Mesh (field)
open Strong.Exterior (Cylinder)
open Strong.Magnetic (info record evaluate)
open Equator.Loop.Time
open scoped Topology

theorem compact_record {Y : Field 2 → ℝ} (hy : Cylinder univ Y) :
    ∃ R : ℝ, Measurable[info (closedBall (0 : Point 2) R)] Y := by
  obtain ⟨s,P,rfl⟩ := hy
  let K := ⋃ f : s, tsupport ⇑f.val.val
  have hc : IsCompact K := isCompact_iUnion fun f => f.val.property.1.isCompact
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_closedBall (0 : Point 2)).mp hc.isBounded
  refine ⟨R,P.continuous.measurable.comp ?_⟩
  let _ : MeasurableSpace (Field 2) := info (closedBall (0 : Point 2) R)
  apply Measurable.of_eval
  intro f
  exact evaluate f.val.property.1 ((subset_iUnion (fun g : s => tsupport ⇑g.val.val) f).trans hR)

/-- Integer lattice radius corresponding to physical radius one. -/
abbrev meshRadius (t : ℕ → ℝ) (n : ℕ) : ℕ := ⌊Real.exp (t n)⌋₊

theorem meshRadius_tendsto {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    Tendsto (meshRadius t) atTop atTop := tendsto_nat_floor_atTop.comp (Real.tendsto_exp_atTop.comp ht)

theorem lattice_support {Y : Field 2 → ℝ} (hy : Cylinder univ Y)
    {S : LatticeFamily} (hS : IsRawField S) (z : Spacing → Spacing) {a : ℕ → Spacing}
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (ha : ∀ n, (a n).val = (Real.exp (t n))⁻¹) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ᶠ n in atTop,
      DependsOn (Y ∘ field S z (a n)) (box (N*meshRadius t n) : Set Site) := by
  obtain ⟨R,hR⟩ := compact_record hy
  obtain ⟨N,hN⟩ := exists_nat_gt (max 1 (2*R))
  have hN₁ : 1 ≤ N := by exact_mod_cast ((le_max_left (1:ℝ) (2*R)).trans hN.le)
  have hNR := (le_max_right (1:ℝ) (2*R)).trans hN.le
  refine ⟨N,hN₁,?_⟩
  filter_upwards [(Real.tendsto_exp_atTop.comp ht).eventually_ge_atTop 2] with n hn
  let E := Real.exp (t n)
  have hE : 0 < E := Real.exp_pos _
  have hfloor : E ≤ 2 * (meshRadius t n : ℝ) := by
    have hf : E < (meshRadius t n : ℝ) + 1 := Nat.lt_floor_add_one E
    change 2 ≤ E at hn
    linarith only [hf,hn]
  refine (Strong.Magnetic.local_lattice hS z (a n) hR).mono ?_
  intro x hx
  have hx' : ‖location (a n) x‖ ≤ R := by simpa only [mem_preimage,mem_closedBall,dist_zero_right] using hx
  apply Equator.Arm.Opening.Guard.mem_box.mpr
  refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr fun j => ?_
  have hj := (norm_le_pi_norm (location (a n) x) j).trans hx'
  rw [Real.norm_eq_abs] at hj
  change |(a n).val * (x j : ℝ)| ≤ R at hj
  rw [abs_mul,abs_of_pos (a n).property,ha n] at hj
  have hy' := mul_le_mul_of_nonneg_left hj hE.le
  change E * (E⁻¹ * |(x j : ℝ)|) ≤ E*R at hy'
  rw [← mul_assoc,mul_inv_cancel₀ hE.ne',one_mul] at hy'
  rw [Int.norm_eq_abs]
  calc
    |(x j : ℝ)| ≤ E*R := hy'
    _ ≤ 2 * (meshRadius t n : ℝ) * R := mul_le_mul_of_nonneg_right hfloor ((norm_nonneg _).trans hx')
    _ = (2*R) * (meshRadius t n : ℝ) := by ring
    _ ≤ (N : ℝ) * (meshRadius t n : ℝ) := mul_le_mul_of_nonneg_right hNR (Nat.cast_nonneg _)
    _ = (↑(N*meshRadius t n) : ℝ) := by norm_cast

theorem framed_layer (V : Ultrafilter Light.Index) (t : ℕ → ℝ) (M : ℕ) :
    Light.Plane.Framed V t (fun n _ => Equator.Plane.layer (M*meshRadius t n)) := by
  refine ⟨(M:ℝ)+1,by positivity,Eventually.of_forall fun p x hx j => ?_⟩
  simp only [Equator.Plane.layer,Fintype.mem_piFinset,Finset.mem_Icc] at hx
  have hM : |(x j : ℝ)| ≤ (↑(M*meshRadius t p.1) : ℝ) :=
    abs_le.mpr ⟨by exact_mod_cast (hx j).1,by exact_mod_cast (hx j).2⟩
  have hp := (Real.exp_pos (t p.1)).le
  refine hM.trans ?_
  rw [Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left (Nat.floor_le hp) (Nat.cast_nonneg M)).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Embedding.Local
end
