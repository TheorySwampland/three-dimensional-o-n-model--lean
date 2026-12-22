module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum.Haar

/-! In mass and momentum coordinates the energy weighted measure is a product. Its mass factor is read on the fixed unit disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum

open Filter MeasureTheory QFTInfra.Foundation NonzeroQFT Set
open Critical.Rotation (EnergyPoint Plane)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinatePacketTransverse coordinatePacketTransverse_at_normal coordinateFieldMirror
    packetEnergyFourierKernel packetEnergyFourier)
open Pair (Mode profile axisPoint)
open scoped Topology InnerProductSpace ENNReal
variable {α : Type*} {f : Filter α} {v : α → ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t s d : ℝ} {b : Mode}

open Complex (I)
variable {G : Point 2 → ℝ} {σ : Measure EnergyPoint}
variable {i : Fin 2} {r : ℝ} {y : Plane}
variable {M R : ℝ} {A : Set ℝ} {g : Plane → ℝ}

def chart (q : EnergyPoint) : ℝ × Plane := (mass q,q.2)

@[fun_prop] theorem continuous_chart : Continuous chart := continuous_mass.prodMk continuous_snd

def weighted (σ : Measure EnergyPoint) := (σ.withDensity energyWeight).map chart

def disk : Set Plane := Metric.ball 0 1

theorem disk_measurable : MeasurableSet disk := Metric.isOpen_ball.measurableSet
theorem disk_finite : volume disk < ∞ := measure_ball_lt_top
theorem disk_pos : 0 < volume disk := Metric.isOpen_ball.measure_pos volume
  ⟨0,Metric.mem_ball_self one_pos⟩

def base (σ : Measure EnergyPoint) : Measure ℝ :=
  (volume disk)⁻¹ • ((weighted σ).restrict (Prod.snd ⁻¹' disk)).map Prod.fst

theorem base_apply (σ : Measure EnergyPoint) (hA : MeasurableSet A) :
    base σ A = (volume disk)⁻¹ * weighted σ (A ×ˢ disk) := by
  rw [base,smul_apply,smul_eq_mul,Measure.map_apply measurable_fst hA,
    Measure.restrict_apply (measurable_fst hA)]
  rfl

theorem weighted_rect (σ : Measure EnergyPoint) (hA : MeasurableSet A)
    {B : Set Plane} (hB : MeasurableSet B) :
    weighted σ (A ×ˢ B) = plane (σ.restrict (mass ⁻¹' A)) B := by
  rw [weighted,plane,Measure.map_apply continuous_chart.measurable (hA.prod hB),
    Measure.map_apply measurable_snd hB,← restrict_withDensity (continuous_mass.measurable hA),
    Measure.restrict_apply (measurable_snd hB),inter_comm]
  rfl

theorem Law.base_rect (h : Law G σ) (hr : Radial G) (hM : 0 ≤ M)
    (hA : MeasurableSet A) (ha : A ⊆ Iic M) :
    ∃ c : NNReal, base σ A = c ∧ ∀ B, MeasurableSet B →
      weighted σ (A ×ˢ B) = base σ A * volume B := by
  obtain ⟨c,hc⟩ := (h.slice hr hM hA ha).haar
  have he : base σ A = (c:ℝ≥0∞) := by
    rw [base_apply _ hA,weighted_rect _ hA disk_measurable,hc,smul_apply]
    change (volume disk)⁻¹ * ((c:ℝ≥0∞) * volume disk) = c
    rw [mul_comm (c:ℝ≥0∞),← mul_assoc,ENNReal.inv_mul_cancel disk_pos.ne' disk_finite.ne,one_mul]
  refine ⟨c,he,fun B hB => ?_⟩
  rw [weighted_rect _ hA hB,hc,he]
  rfl

theorem Law.base_local (h : Law G σ) (hr : Radial G) : IsLocallyFiniteMeasure (base σ) := by
  refine ⟨fun x => ⟨Iic (|x|+1),Iic_mem_nhds (by linarith [le_abs_self x]),?_⟩⟩
  obtain ⟨c,hc,-⟩ := h.base_rect hr (M := |x|+1) (by positivity) measurableSet_Iic (by rfl)
  rw [hc]; exact ENNReal.coe_lt_top

theorem Law.product (h : Law G σ) (hr : Radial G) :
    weighted σ = (base σ).prod volume := by
  have hμ := h.base_local hr
  symm
  apply Measure.prod_eq
  intro A B hA hB
  let S (n : ℕ) := A ∩ Iic (n:ℝ)
  have hs : Monotone S := fun _ _ hmn => inter_subset_inter_right _ (Iic_subset_Iic.mpr
    (Nat.cast_le.mpr hmn))
  have hu : ⋃ n, S n = A := by
    ext x
    simp only [S,mem_iUnion,mem_inter_iff,mem_Iic]
    exact ⟨fun ⟨_,ha,_⟩ => ha,fun ha => (exists_nat_ge x).imp fun n hn => ⟨ha,hn⟩⟩
  have ht : Monotone (fun n => S n ×ˢ B) := fun _ _ hmn =>
    Set.prod_mono (hs hmn) Subset.rfl
  conv =>
    lhs
    rw [← hu,iUnion_prod_const,ht.measure_iUnion]
  conv =>
    rhs
    rw [← hu,hs.measure_iUnion,mul_comm,ENNReal.mul_iSup]
  apply iSup_congr
  intro n
  obtain ⟨_,_,he⟩ := h.base_rect hr (M := n) (Nat.cast_nonneg n)
    (hA.inter measurableSet_Iic) inter_subset_right
  exact (he B hB).trans (mul_comm ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum
end
