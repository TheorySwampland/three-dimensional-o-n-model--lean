module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Result.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Reference.Basic

/-! Reference normalization with the first reading set to one. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg

open Collision QFTInfra.Foundation
open FirstZero.Return (Tail)
open Collision.Ring (factor)

variable {ν : Path} {z : UnitFn}

theorem response_one_at (U : Tail) (h : SeparatedBound ν z U) (Γ : Ring.Gauge)
    (B : ℝ) (A D : List (Point 2)) (y : Point 2) :
    responseAt U ν z Γ B A D [] [y] = joint U ν z A (D ++ [y]) / (2 * Γ.rate B) := by
  have hz : joint U ν z [] [y] = 0 := joint_unbalanced_sep U h (by simp) (by simp)
  have hb := Collision.Odd.blend_replicate (joint U ν z) A D [] [] y y 0 1
  norm_num [Collision.Odd.repeated, Finset.sum_range_succ, hz, joint_vacuum_sep U h] at hb
  rw [responseAt, hb, Collision.Odd.normalAt, List.length_singleton, pow_one]
  ring

theorem packet_one_at (U : Tail) (h : SeparatedBound ν z U) (Γ : Ring.Gauge) (y v : Point 2) :
    packetAt U ν z Γ (1/2) [] [y] v = baseAt Γ * legAt U ν z Γ y v := by
  rw [packetAt, response_one_at U h Γ, baseAt, legAt, List.cons_append, List.nil_append]
  ring

variable {U : Tail} {S : LatticeFamily} {μ : FieldLaw 2}
    {Γ : Ring.Gauge} {H R ε : ℝ} {y : Point 2} {d : ℕ}

theorem reference_response_at (hy : UnitAt Γ y) (h : SampleAt ν S z μ Γ U) :
    responseAt U ν z Γ (1/2) [0] [] [] [y] = baseAt Γ := by
  rw [response_one_at U h.toSeparatedBound Γ, List.nil_append, h.joint_pair hy.ne_zero.symm,
    hy.kernel, baseAt]

theorem reference_source_at (hy : UnitAt Γ y) (h : SampleAt ν S z μ Γ U)
    (hH : 0 < H) (hH' : H ≤ 1/2) (hd : 4 ≤ d) (hR : 1 ≤ R) (hε : 0 < ε) :
    ∃ ζ : ℝ, 0 < ζ ∧ SourceAt U ν z Γ H R ζ ε (1/2) d [] [y] (baseAt Γ) := by
  obtain ⟨w, hx, hw⟩ := hy.wall
  have hs : ∀ x ∈ [] ++ [y], 0 < w.gap x := by simpa using hw
  have hr : |responseAt U ν z Γ (1/2) [0] [] [] [y]| ≤ R := by
    rw [reference_response_at hy h, abs_of_pos (base_pos_at Γ)]
    exact (base_le_at h).trans hR
  simpa only [reference_response_at hy h] using source_at (hy.admits hH hH' hd) h hx hs hr hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg
