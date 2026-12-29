module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Many
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Refresh
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier.Cyclic

/-! The unread hole makes the vacuum record equivalent to one refreshment. Hence
the conditional chart has the null events of each two-hole chart. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Set MeasureTheory Filter ProbabilityTheory
open Critical
open Planar.Recovery.Plane (space)
open Planar.Recovery.Plane.Arm.Product (Chart Code Records Omit Uses)

variable {ι : Type} {μ : FieldLaw 2} {h : ι → Set ℂ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {j : space μ →ₗᵢ[ℂ] H}

omit [CompleteSpace H] in
private theorem null_of_marks {S : Set (Field 2)} (hS : Marks j S (0 : H)) : μ.toMeasure S = 0 := by
  obtain ⟨y,hy,hj⟩ := hS
  have hz : y = 0 := j.injective (hj.trans (map_zero j).symm)
  rw [hz] at hy
  have hs : ∀ᵐ φ ∂μ.toMeasure, φ ∉ S := by
    filter_upwards [hy,Lp.coeFn_zero ℂ 2 μ.toMeasure] with φ h₁ h₂ hφ
    change (0 : Lp ℂ 2 μ.toMeasure) φ = _ at h₁
    rw [h₂,indicator_of_mem hφ] at h₁
    exact zero_ne_one h₁
  exact measure_eq_zero_iff_ae_notMem.mpr hs

/-- A null event of a two-hole chart has zero field probability. -/
theorem Pairing.vacuum_null {X Y : Set ℂ} (P : Pairing Ω M D j X Y) (s : Sector Ω M D j)
    {T : Set (Code × (Fin 2 → Code))} (hT : MeasurableSet T) (hz : P.q.law T = 0) :
    μ.toMeasure (P.record.read ⁻¹' T) = 0 := by
  have hm := (P.restricts s T hT).marks s.vacuum
  have ho : P.op T hT = 0 := by
    rw [Pairing.op,(Planar.Recovery.Plane.Arm.Product.cut_null P.q.law T hT).mpr hz,map_zero]
  rw [ho] at hm
  exact null_of_marks hm

variable [DecidableEq ι] [Fintype ι] [Nontrivial ι]
    (hopen : ∀ i, IsOpen (h i)) (hne : ∀ i, (h i).Nonempty) (s : Sector Ω M D j)
    (P : ∀ i, Pairing Ω M D j (h i) (others h i)) (K : Codes μ h)
    {E : Set (Code × (ι → Code))} {hE : MeasurableSet E}
    (r : ∀ i, Records (K.chart E hE) (P i).q (sides i))
    (hc : ∀ i, K.c =ᵐ[μ.toMeasure] (r i).base ∘ (P i).record.c)
    (hr : ∀ i, K.read =ᵐ[μ.toMeasure] (r i).map ∘ (P i).record.read)

include hopen hne s hc hr in
/-- Resampling one slot has the vacuum null events whenever another hole is not read. -/
theorem omission : (K.chart E hE).Omission (μ.toMeasure.map K.read) := by
  intro i l hil S hS ho
  rw [← refresh_null (P i) K (r i) (hc i) (hr i) S hS,Measure.map_apply K.measurable_read hS]
  have he : μ.toMeasure (K.read ⁻¹' S) =
      μ.toMeasure ((P i).record.read ⁻¹' ((r i).map ⁻¹' S)) := by
    refine measure_congr ?_
    filter_upwards [hr i] with φ hφ
    change K.read φ ∈ S ↔ (r i).map ((P i).record.read φ) ∈ S
    rw [hφ]
    rfl
  rw [he]
  constructor
  · exact (P i).record.null s (P i).multipliers _ ((r i).measurable_map hS) (hopen l) (hne l)
      (op_omit hopen hne s P K r hr i l S hS ho)
  · exact (P i).vacuum_null s ((r i).measurable_map hS)

omit [DecidableEq ι] [Fintype ι] [Nontrivial ι] in
/-- The common record is the first marginal of the joint record. -/
theorem common_law : (μ.toMeasure.map K.read).fst = (K.chart E hE).base :=
  Measure.fst_map_prodMk K.measurable_common (measurable_pi_iff.mpr K.measurable_slot)

include hopen hne s hc hr in
/-- The conditional product law is equivalent to the coded two-hole law. -/
theorem chart_law (i : ι) (S : Set (Code × (ι → Code))) (hS : MeasurableSet S) :
    (P i).q.law ((r i).map ⁻¹' S) = 0 ↔ (K.chart E hE).law S = 0 := by
  have := (Measure.isProbabilityMeasure_map_iff K.measurable_read.aemeasurable (μ := μ.toMeasure)).2 inferInstance
  have hu : Uses (insert i (Finset.univ.erase i)) S := by
    intro c x y hxy
    have he : x = y := funext fun k => hxy k (by
      rw [Finset.insert_erase (Finset.mem_univ i)]
      exact Finset.mem_univ k)
    rw [he]
  rw [refresh_null (P i) K (r i) (hc i) (hr i) S hS,← Chart.extension_null _ i S _ hS,
    Chart.proper_null _ _ (common_law K) (omission hopen hne s P K r hc hr) i (Finset.univ.erase i)
      (Finset.notMem_erase i _) _ (Chart.measurable_extension _ i S hS) (Chart.uses_extension _ i S hu),
    Chart.extension_null _ i S _ hS,Chart.refresh_law]

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
