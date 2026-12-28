module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount

/-! The actual pair of inserted nets. On adjacent scales, the width
of the joint window expressed in either mesh is at most four times
the chosen depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

theorem PlanBound.mono {Ξ : Type*} [MeasurableSpace Ξ] {π : Measure Ξ} {ν : Grid.Law}
    {r : ℕ} {X : Ξ → Site → Observable} {H K : ℝ}
    (h : PlanBound π ν r X H) (hle : H ≤ K) : PlanBound π ν r X K :=
  ⟨h.nonneg.trans hle, h.measurable, h.finite, h.state, h.support, h.centered,
    h.reflect, h.free, h.mass_le.trans hle, h.sixth, h.sixth_le.trans hle⟩

namespace Nets

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {r : ℕ} {M D q a : ℝ}

theorem jointPrice_le (hm : 1 ≤ M) (hD : jointPrice N.k W * 4 ^ 27 ≤ D) (hq : 27 ≤ q) :
    jointPrice N.k W * (4 * M) ^ 27 ≤ D * M ^ q := by
  have hpos := jointPrice_pos W N.k
  have hD' : 0 ≤ D := (by positivity : 0 ≤ jointPrice N.k W * 4 ^ 27).trans hD
  have hm' : 0 ≤ M := zero_le_one.trans hm
  rw [mul_pow, ← mul_assoc]
  refine mul_le_mul hD ?_ (by positivity) hD'
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hm (by norm_num; exact hq)

theorem palmEstimate (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (p : Part) (b : Bool) (hr : 2 * N.reach ≤ r) (hM : ∀ b, N.depth b ≤ 4 * M)
    (he : Function.Even W.value) (hm : 1 ≤ M)
    (hD : jointPrice N.k W * 4 ^ 27 ≤ D) (hq : 27 ≤ q)
    (hs : (∫ ω, wallReading ν (total r (N.changes W ν p b ω)) r ∂(N.palmLaw b).toMeasure) ≤
      D * M ^ q * Real.exp (-(a * M))) :
    PalmEstimate (N.palmLaw b).toMeasure ν r (N.changes W ν p b) a D q M := by
  have h := (N.planBound W hν hc p b hr hM he).mono (N.jointPrice_le W hm hD hq)
  obtain ⟨h₂, hle⟩ := N.joint_mass_two W hν hc p b hr hM
    (μ := freeCube r) (Or.inr ⟨r, le_rfl, rfl⟩)
  exact ⟨h, h₂, hle.trans (N.jointPrice_le W hm hD hq), hs⟩

end Nets


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
