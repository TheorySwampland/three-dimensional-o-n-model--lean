module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Grid.Order
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Upper
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Dose
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The scaled response to any uniformly bounded positive array is bounded at every lattice site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Grid

open Critical NonGaussian StatisticalMechanics Filter MeasureTheory Real Set
open Stress.Fixed Stress.Fixed.Gap
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Equator.Quiet.Profile
open Equator.Quiet.Sphere
open QFTInfra.Foundation (Point)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {a b c : Site → ℝ} {Λ Ω : Finset Site} {i j : Site} {t B C L : ℝ}

open StatisticalMechanics.PhaseDiagram
open NonGaussian.Threshold (betaChi_pos)
open Probe.Box (axial)

theorem upper (hν : IsFreeBoundaryState betaChi ν) (hB : 0 ≤ B) :
    ∃ U > (0:ℝ), ∃ N : ℕ, ∀ t : ℝ, N ≤ width t → ∀ a : Site → ℝ, Local a → 0 ≤ a →
      (∀ y, a y ≤ scale ν t * B) → ∀ i, reading ν a i / amp ν t ≤ U := by
  obtain ⟨L,hL,hl⟩ := grid hν
  have hL' := zero_lt_one.trans_le hL
  obtain ⟨C,hC,h⟩ := Screen.Dose.local_bound hν Current.bounded_twist (mul_nonneg hB hL'.le)
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨C*L,mul_pos hC hL',N,fun t ht a ha h₀ h₁ i => ?_⟩
  have hx (y : Site) : a y ≤ B*L / Report.unit ν (width t) := by
    refine (h₁ y).trans ?_
    rw [scale,← scale_eq]
    exact (mul_le_mul_of_nonneg_right (hl t).2.1 hB).trans_eq (by ring)
  apply le_of_tendsto ((limit hν ha i).div_const (amp ν t))
  filter_upwards [eventually_ge_atTop {i}] with Λ hi
  let j : ↥Λ := ⟨i,hi (Finset.mem_singleton_self _)⟩
  have hb := (hN (width t) ht i Λ j (XY.freeCoupling betaChi Λ Λ)
    (XY.freeCoupling_nonneg betaChi_pos.le _ _) le_rfl a h₀ (fun y _ => hx y)).1
  have hm : j.val ∈ move i (box (4*width t)) := by
    have hz := (mem_move i 0).mpr (show (0:Site) ∈ box (4*width t) from
      mem_box_norm.mpr (by rw [norm_zero]; positivity))
    rw [add_zero] at hz
    exact hz
  have hu : axial (restrict Λ a) (atSite Λ i) ≤
      C * Report.unit ν (width t) / (width t:ℝ)^3 :=
    (single j.property a).trans_le ((spin_mean j j a).trans_le (hb j hm))
  exact (div_le_div_of_nonneg_right hu (amp_pos ..).le).trans
    ((show C * Report.unit ν (width t) / (width t:ℝ)^3 / amp ν t =
      C*(Report.unit ν (width t)/(width t:ℝ)^3 * (amp ν t)⁻¹) by ring).trans_le
        (mul_le_mul_of_nonneg_left (hl t).2.2 hC.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Grid
end
