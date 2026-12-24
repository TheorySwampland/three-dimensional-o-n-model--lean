module

public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Agent
public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Displace

/-! The gradient at the representatives is paid by the energy for almost every
environment. In the mean this gives a weighted energy of the order of the scale.  -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact

open MeasureTheory
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m m' m₂ : ℕ → ℝ} {b B C G : ℝ} {R : ℕ}
  {U : Site → Ω → ℝ} {c D : LatticeBond → Ω → ℝ} {π : Ω → Site → Site}

/-- The gradient of a function read at the representatives, divided by the
weights, is at most G times its energy. -/
def Detoured (μ : Measure Ω) (G : ℝ) (c D : LatticeBond → Ω → ℝ) (π : Ω → Site → Site) : Prop :=
  ∀ᵐ ω ∂μ, ∀ u : Site → ℝ,
    ∑' e : LatticeBond, ENNReal.ofReal ((u (π ω (target e)) - u (π ω e.1)) ^ 2 / D e ω) ≤
      ENNReal.ofReal G * ∑' e : LatticeBond, ENNReal.ofReal (c e ω * (u (target e) - u e.1) ^ 2)

/-- Weights with bounded moments which are at least one. -/
structure Weighted (μ : Measure Ω) (m : ℕ → ℝ) (D : LatticeBond → Ω → ℝ) : Prop where
  moderate : ∀ e, Moderate μ m (D e)
  one_le : ∀ e, ∀ᵐ ω ∂μ, 1 ≤ D e ω

theorem Rough.lintegral_energy (h : Rough μ m C R U c) (hc : Elliptic μ m' c) :
    ∫⁻ ω, ∑' e : LatticeBond, ENNReal.ofReal (c e ω * (U (target e) ω - U e.1 ω) ^ 2) ∂μ ≤
      ENNReal.ofReal (C * R) := by
  have hi (e : LatticeBond) : Integrable (fun ω => c e ω * (U (target e) ω - U e.1 ω) ^ 2) μ := by
    have hd := (h.field (target e)).sub (h.field e.1)
    refine ((hc.moderate e).mul (hd.mul hd)).integrable_one.congr (.of_forall fun ω => ?_)
    change _ * (_ * _) = _ * _ ^ 2
    rw [sq]
  have h0 (e : LatticeBond) : ∀ᵐ ω ∂μ, 0 ≤ c e ω * (U (target e) ω - U e.1 ω) ^ 2 := by
    filter_upwards [hc.nonneg e] with ω hω
    exact mul_nonneg hω (sq_nonneg _)
  rw [lintegral_tsum fun e => (hi e).aestronglyMeasurable.aemeasurable.ennreal_ofReal]
  rw [_root_.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  rw [Finset.sum_congr rfl fun e _ => (ofReal_integral_eq_lintegral_ofReal (hi e) (h0 e)).symm,
    ← ENNReal.ofReal_sum_of_nonneg fun e _ => integral_nonneg_of_ae (h0 e)]
  exact ENNReal.ofReal_le_ofReal (h.energy F)

/-- The array read at its representatives. -/
theorem Rough.smooth [IsProbabilityMeasure μ] (h : Rough μ m C R U c) (hR : 1 ≤ R)
    (hc : Elliptic μ m' c) (hπ : Nearby μ b B π) (hD : Weighted μ m₂ D) (hG : 0 ≤ G)
    (hg : Detoured μ G c D π) :
    Smooth μ (fun q => moved b B m q + m₂ q) (G * C) R (fun x ω => U (π ω x) ω) D := by
  have hV (x : Site) := hπ.moderate h.field x
  have hC : 0 ≤ C := by
    have h0 := h.energy ∅
    rw [Finset.sum_empty] at h0
    exact nonneg_of_mul_nonneg_left h0 (by exact_mod_cast hR)
  refine ⟨fun x => (hV x).mono fun q => ?_, fun e => (hD.moderate e).mono fun q => ?_, hD.one_le,
    fun F => ?_⟩
  · exact le_add_of_nonneg_right ((hD.moderate (0, 0)).nonneg q)
  · exact le_add_of_nonneg_left ((hV 0).nonneg q)
  have hi (e : LatticeBond) :
      Integrable (fun ω => (U (π ω (target e)) ω - U (π ω e.1) ω) ^ 2 / D e ω) μ := by
    have hd := (hV (target e)).sub (hV e.1)
    refine ((hd.mul hd).div (hD.moderate e) (hD.one_le e)).integrable_one.congr
      (.of_forall fun ω => ?_)
    change _ * _ / _ = _ ^ 2 / _
    rw [sq]
  have h0 (e : LatticeBond) : ∀ᵐ ω ∂μ, 0 ≤ (U (π ω (target e)) ω - U (π ω e.1) ω) ^ 2 / D e ω := by
    filter_upwards [hD.one_le e] with ω hω
    exact div_nonneg (sq_nonneg _) (by linarith)
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun e _ => integral_nonneg_of_ae (h0 e),
    Finset.sum_congr rfl fun e _ => ofReal_integral_eq_lintegral_ofReal (hi e) (h0 e),
    ← lintegral_finsetSum' _ fun e _ => (hi e).aestronglyMeasurable.aemeasurable.ennreal_ofReal]
  calc ∫⁻ ω, ∑ e ∈ F, ENNReal.ofReal ((U (π ω (target e)) ω - U (π ω e.1) ω) ^ 2 / D e ω) ∂μ ≤
      ∫⁻ ω, ENNReal.ofReal G *
        ∑' e : LatticeBond, ENNReal.ofReal (c e ω * (U (target e) ω - U e.1 ω) ^ 2) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hg] with ω hω
        exact (_root_.sum_le_tsum F).trans (hω fun x => U x ω)
    _ ≤ ENNReal.ofReal G * ENNReal.ofReal (C * R) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right (h.lintegral_energy hc) _
    _ = ENNReal.ofReal (G * C * R) := by rw [← ENNReal.ofReal_mul hG, mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact
end
