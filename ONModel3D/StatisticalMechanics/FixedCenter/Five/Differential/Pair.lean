module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential.Endpoint
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Monotone
import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Compact
import ONModel3D.StatisticalMechanics.FixedCenter.Five.Matrix.Diagonal
import Mathlib.Tactic.Ring

/-! Add the two endpoint integration inequalities on their common transport plan.
This yields the coordinate derivative cost of heat.md (7). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential

open MeasureTheory Set Transport Heat

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → ℝ}
  {μ ν : Measure (ι → ℝ)}
  {π : Measure ((ι → ℝ) × (ι → ℝ))} {p q : (ι → ℝ) → ℝ}
  {Sp Sq : (ι → ℝ) → (ι → ℝ)} {c : ℝ → ℝ} {L : ℝ}
local notation "E" => (ι → ℝ)
local notation "P" => ((ι → ℝ) × (ι → ℝ))

/-- The contribution of one coordinate to the derivative cost. -/
def charge (c : ℝ → ℝ) (π : Measure P) (z : P) (i : ι) : ℝ :=
  Transport.weight c z i * (jac (Transport.target π) z.1 i i + (jac (Transport.target π) z.1)⁻¹ i i - 2)

/-- The trace cost of the transport differential and its inverse. -/
def debit (c : ℝ → ℝ) (π : Measure P) (z : P) : ℝ := ∑ i, charge c π z i

theorem ae_charge_lower (hc : Smooth c) (hr : Regular (Icc 0 d) c π) :
    ∀ᵐ z ∂π, ∀ i, Transport.weight c z i * max (1 - jac (Transport.target π) z.1 i i) 0 ^ 2 ≤ charge c π z i := by
  filter_upwards [hr.ae] with z hz
  have hpos : ∀ i, 0 < Transport.weight c z i := fun i => hc.pos _
  exact fun i => mul_le_mul_of_nonneg_left
    (Linear.sq_posPart_le_diag_add_inv_sub_two hpos hz.2.2.2.2.2 i) (hpos i).le

theorem ae_charge_nonneg (hc : Smooth c) (hr : Regular (Icc 0 d) c π) :
    ∀ᵐ z ∂π, ∀ i, 0 ≤ charge c π z i := by
  filter_upwards [ae_charge_lower hc hr] with z hz
  exact fun i => (mul_nonneg (hc.pos _).le (sq_nonneg _)).trans (hz i)

theorem ae_target_derivative (hπ : IsPlan μ ν π) (hr : Regular (Icc 0 d) c π) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ (Transport.target π) x :=
  hr.ae_target hπ (R := fun z => DifferentiableAt ℝ (Transport.target π) z.1)
    (hr.ae.mono fun _ hz => hz.2.2.1)

theorem ae_source_derivative (hπ : IsPlan μ ν π) (hr : Regular (Icc 0 d) c π) :
    ∀ᵐ y ∂ν, DifferentiableAt ℝ (Transport.source π) y :=
  hr.ae_source hπ (R := fun z => DifferentiableAt ℝ (Transport.source π) z.2)
    (hr.ae.mono fun _ hz => hz.2.2.2.1)

variable [IsProbabilityMeasure μ]

theorem integrable_pairing (hp : HasDensity (Icc 0 d) p μ) (hq : HasDensity (Icc 0 d) q ν)
    (hSp : LogSlope d p Sp) (hSq : LogSlope d q Sq)
    (hc : Smooth c) (hπ : IsPlan μ ν π) (i : ι) :
    Integrable (fun z => speed c z i * (Sp z.1 i - Sq z.2 i)) π := by
  have hp' : ContinuousOn (fun z : P => Sp z.1 i) (Icc 0 d ×ˢ Icc 0 d) :=
    ((continuous_apply i).comp_continuousOn hSp.cont).comp continuousOn_fst fun _ h => h.1
  have hq' : ContinuousOn (fun z : P => Sq z.2 i) (Icc 0 d ×ˢ Icc 0 d) :=
    ((continuous_apply i).comp_continuousOn hSq.cont).comp continuousOn_snd fun _ h => h.2
  exact hπ.integrable isCompact_Icc (hp.ae_mem measurableSet_Icc) (hq.ae_mem measurableSet_Icc)
    (((continuous_apply i).comp hc.continuous_speed).continuousOn.mul (hp'.sub hq'))

theorem integral_charge (hd : ∀ i, 0 < d i) (hp : HasDensity (Icc 0 d) p μ)
    (hq : HasDensity (Icc 0 d) q ν) (hSp : LogSlope d p Sp) (hSq : LogSlope d q Sq)
    (hc : RegularCost c L) (hπ : IsPlan μ ν π) (hr : Regular (Icc 0 d) c π) (i : ι) :
    Integrable (fun z => charge c π z i) π ∧
      (∫ z, charge c π z i ∂π) ≤ ∫ z, speed c z i * (Sp z.1 i - Sq z.2 i) ∂π := by
  obtain ⟨hi, hx⟩ := integral_change hd hp hSp hr.target (forward hc) (ae_target_derivative hπ hr) i
  obtain ⟨hj, hy⟩ := integral_change hd hq hSq hr.source (reverse hc) (ae_source_derivative hπ hr) i
  let X := change Sp (Transport.target π) (deriv c) (deriv (deriv c)) i
  let Y := change Sq (Transport.source π) (fun t => -deriv c (-t)) (fun t => deriv (deriv c) (-t)) i
  have h1 := hπ.integrable_fst hi
  have h2 := hπ.integrable_snd hj
  have h3 := integrable_pairing hp hq hSp hSq hc.toSmooth hπ i
  have he : (fun z => charge c π z i) =ᵐ[π] fun z =>
      speed c z i * (Sp z.1 i - Sq z.2 i) - (X z.1 + Y z.2) := by
    filter_upwards [hr.ae] with z hz
    simp only [charge, speed, Transport.weight, X, Y, change, hz.1, hz.2.1, hz.2.2.2.2.1, neg_sub]
    ring
  refine ⟨(h3.sub (h1.add h2)).congr he.symm, ?_⟩
  erw [integral_congr_ae he, integral_sub h3 (h1.add h2), integral_add h1 h2,
    hπ.integral_fst hi.aestronglyMeasurable, hπ.integral_snd hj.aestronglyMeasurable]
  exact sub_le_self _ (add_nonneg hx hy)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential
end
