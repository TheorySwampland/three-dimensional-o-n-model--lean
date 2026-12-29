module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Seam.Thin

/-! A small endpoint box may meet the retained record. The conditional
corner bound only uses the positive distance of the test from this box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Seam

open Critical Filter Finset MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Arm.Opening.Guard (Flat corner mem_cube swap)
open Stress.Fixed.Construction.Displacement
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {l : Filter ℕ} {a : ℕ → Spacing}

theorem endpoint_cost (hν : IsFreeBoundaryState betaChi ν)
    (ha : Tendsto (fun i => (a i).val) l (𝓝 0))
    {d ε : ℝ} (hd : 0 < d) (hε : 0 < ε) :
    ∃ b > (0:ℝ), ∀ᶠ i in l, ∀ (J K P : Finset Site) (o : Site),
      Flat J → (∀ x ∈ P, (a i).val*‖x-o‖ ≤ b) →
      (∀ y ∈ K, d ≤ (a i).val*‖y-o‖) →
      Report.Layer.cmi ν J K P ≤ ε := by
  obtain ⟨m,hm⟩ := corner hν ε hε
  let b := d/(4*((m:ℝ)+1))
  have hb : 0 < b := by dsimp only [b]; positivity
  let n (i : ℕ) : ℕ := ⌈b*(a i).val⁻¹⌉₊
  have hn : Tendsto n l atTop := tendsto_nat_ceil_atTop.comp ((inverse_mesh ha).const_mul_atTop hb)
  refine ⟨b,hb,?_⟩
  filter_upwards [hn.eventually hm,ha.eventually_le_const hb] with i hi hi'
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
  rw [swap ν J K P]
  apply hi o J P K hJ
  · exact fun x hx => mem_cube.mpr (((le_div_iff₀' hA).mpr (hP x hx)).trans hl)
  · refine Finset.disjoint_left.mpr fun y hy hz => ?_
    have hh := mul_le_mul_of_nonneg_left (mem_cube.mp hz) hA.le
    exact hsmall.not_ge ((hK y hy).trans hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Seam
end
