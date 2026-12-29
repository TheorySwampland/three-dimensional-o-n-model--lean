module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cross.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cross.Whole

/-! On every vanishing mesh with a nonzero magnetic limit the predictor
given all spins at time zero converges on the original coupling. The
two time orientations jointly generate the full limiting field. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane

open Critical Scaling Filter MeasureTheory
open NonGaussian (betaChi)
open Strong
open Selection.Letter.Packet.Field.Plane (zeroRecord)
open Separation.Transfer (Square)
open scoped Topology

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {μ : FieldLaw 2}
    {z : Spacing → Spacing} {a : ℕ → Spacing}

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2}
    {X : Field 2 → ℝ} {Z : ℕ → Ω → ℝ}

theorem Realization.forecast
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hX : MemLp X 2 μ.toMeasure) (hZ : ∀ n, MemLp (Z n) 2 ν.toMeasure)
    (hx : Square ρ (fun n => Z n ∘ π n) (X ∘ G)) :
    Square ρ (fun n => ν.toMeasure[Z n | face] ∘ π n) (μ.toMeasure[X | zeroRecord] ∘ G) := by
  obtain ⟨b,hb⟩ := Block.generates future μ
  obtain ⟨c,hc⟩ := Block.generates past μ
  have hm := Cross.whole hν hS ha hl hn hX
  refine ⟨(hX.condExp (m := zeroRecord) one_le_two).comp_measurePreserving r.field,
    fun n => ((hZ n).condExp (m := face) one_le_two).comp_measurePreserving (r.mesh n),?_⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hd : 0 < ε / 33 := by positivity
  obtain ⟨j,u,he⟩ := Block.Union.Extend.approximate hb hc hm hX hd
  have ht := Cross.table r hν hS ha hl hn hb hc j u
  have hv := ht.direct
  unfold Block.Union.Extend.Match at hv
  filter_upwards [hx.limit.eventually_lt_const hd, hv.eventually_lt_const hd,
    ht.square.limit.eventually_lt_const hd] with n hz hy hp
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  exact (Strong.Extension.compare (r.mesh n) r.field face zeroRecord (hZ n) (ht.initial n)
    hX ht.final hz he hy hp).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane
