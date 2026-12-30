module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Remote.Annulus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The relative estimate holds on the product filter. The law may
approach its reference independently of the test separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open MeasureTheory Filter Recovery.Smooth.Exterior
open QFTInfra.Foundation (Point)
open scoped Topology RealInnerProductSpace
namespace Decorrelation

variable {B C q θ c J : ℝ} {μ : FieldLaw 2} {k : ℕ}

/-- The exposure of a pair is made only for ratios above a fixed
threshold. There is no restriction on the number of sites used at
either end. -/
def Exposed (μ : FieldLaw 2) (B C q θ : ℝ) : Prop :=
  ∀ {r t : ℕ} {X Y : Field 2 → ℝ}, B^2 * (1+(r:ℝ)) ≤ t →
    Measurable[information (core (1+(r:ℝ)))] X →
    Measurable[information (outside t)] Y →
    (∀ ω, X ω ∈ Set.Icc (0:ℝ) 1) → (∀ ω, Y ω ∈ Set.Icc (0:ℝ) 1) →
    ∃ n : ℕ, (t:ℝ) ≤ B^(n+3) * (1+(r:ℝ)) ∧
      Bound C q θ (∫ ω, X ω ∂μ.toMeasure) (∫ ω, Y ω ∂μ.toMeasure)
        (∫ ω, X ω * Y ω ∂μ.toMeasure) n

private theorem unit (μ : FieldLaw 2) {X : Field 2 → ℝ} {D : Set (Point 2)}
    (hm : Measurable[information D] X) (hx : ∀ ω, X ω ∈ Set.Icc (0:ℝ) 1) :
    (∫ ω, X ω ∂μ.toMeasure) ∈ Set.Icc (0:ℝ) 1 := by
  have hi : Integrable X μ.toMeasure :=
    (integrable_const (1:ℝ)).mono' (hm.mono (information_le _) le_rfl).aestronglyMeasurable
      (.of_forall fun ω => by rw [Real.norm_of_nonneg (hx ω).1]; exact (hx ω).2)
  exact ⟨integral_nonneg fun ω => (hx ω).1,
    (integral_mono hi (integrable_const 1) (fun ω => (hx ω).2)).trans_eq (by simp)⟩

theorem transfer (hB : 1 < B) (hq : 0 ≤ q) (hQ : q ≤ (B^(4*k))⁻¹)
    (hθ : 0 ≤ θ) (hθ' : θ < 1) (C : ℝ) (hc : 0 < c) (hJ : 0 < J) (hk : J ≤ c*k) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ μ : FieldLaw 2, Exposed μ B C q θ → Remote μ d c J := by
  filter_upwards [self_mem_nhdsWithin,steps B hc 0,
    relative hB hq hQ hθ hθ' C hc hJ hk] with d hd hs he μ h r t X Y hr hx hy hu hv
  change 0 < d at hd
  rw [add_comm] at hr
  have ht : B^2 * (1+(r:ℝ)) ≤ t := by
    calc
      _ ≤ B^2 * (d^c * t) := mul_le_mul_of_nonneg_left hr (sq_nonneg _)
      _ = d^c * B^2 * t := by ring
      _ ≤ t := mul_le_of_le_one_left (Nat.cast_nonneg _)
        ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB.le
          (by decide : 2 ≤ 0+3)) (Real.rpow_pos_of_pos hd c).le).trans hs.le)
  obtain ⟨n,hn,hpair⟩ := h ht hx hy hu hv
  have hl : 1 ≤ d^c * B^(n+3) := by
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < 1+(r:ℝ))).mp
    rw [one_mul,mul_assoc]
    exact hr.trans (mul_le_mul_of_nonneg_left hn (Real.rpow_pos_of_pos hd c).le)
  exact he n hl _ _ _ (unit μ hx hu) (unit μ hy hv) hpair

variable {ι : Type*} {l : Filter ι} {P : ι → FieldLaw 2}

def Cuts (l : Filter ι) (P : ι → FieldLaw 2) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ B > (1:ℝ), ∃ C q θ : ℝ, 0 ≤ q ∧ q ≤ (B^(4*k))⁻¹ ∧
    0 ≤ θ ∧ θ < 1 ∧ ∀ᶠ i in l, Exposed (P i) B C q θ

theorem Cuts.remote (h : Cuts l P) (hc : 0 < c) (hJ : 0 < J) :
    ∀ᶠ z in l ×ˢ 𝓝[>] (0:ℝ), Remote (P z.1) z.2 c J := by
  obtain ⟨k,hk⟩ := exists_nat_gt (J/c)
  have hk' : 1 ≤ k := Nat.cast_pos.mp ((div_pos hJ hc).trans hk)
  obtain ⟨B,hB,C,q,θ,hq,hQ,hθ,hθ',hp⟩ := h k hk'
  have hu := transfer hB hq hQ hθ hθ' C hc hJ
    (by rw [mul_comm]; exact ((div_lt_iff₀ hc).mp hk).le)
  filter_upwards [tendsto_fst.eventually hp,tendsto_snd.eventually hu] with z h₁ h₂
  exact h₂ _ h₁

end Decorrelation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
