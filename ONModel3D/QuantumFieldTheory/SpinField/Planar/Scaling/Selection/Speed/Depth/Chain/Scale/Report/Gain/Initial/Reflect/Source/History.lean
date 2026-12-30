module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Source.Build
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Volume
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Opening.Reading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Use the full cover and weighted distance to supply histories with one polynomial bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Source

open Filter MeasureTheory Reference Carrier Readout Stage
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Real (log exp sqrt)
open Trace (close_to_zero log_large)
open Shape (Physics Request Stock allowance cutoff extra)
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {B J m ℓ r n R a b : ℕ} {C c d y u ε : ℝ} {p q : Letters A}
    {f g : ∀ t, Word A t → ℝ} {P : Physics} {s : Request P B y u ε} {r₀ : ℕ}

open Carrier.Tier (Route)
open NonGaussian (betaChi)

local notation "Ω" => SpinConfiguration 2

def Archive (ν : ProbabilityMeasure Ω) (r : Route A (Word A b)) (η κ α D : ℝ) : Prop :=
  ∀ (a : ℕ) (W : ℝ), ∃ C > (0:ℝ), ∃ Z ≥ W, ∃ J : ℕ,
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∃ K : ℕ, (K:ℝ) ≤ C*(1-log d) ∧
      ∀ p q : ℕ → Letters A, Trace.Leading ν b r η κ α D (fun _ => True) K p →
        Trace.Backed ν b r η κ K q → (∀ i ≤ K, distance 2 a (p i) (q i) ≤ d) →
        History (p 0) (q 0) Z J d

theorem archive {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ > (0:ℝ), ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {b : ℕ} {r : Route A (Word A b)} {η κ α D : ℝ},
      1 ≤ b → η ≤ δ → 0 < κ → 0 < α → 0 < D → Archive ν r η κ α D := by
  obtain ⟨δ,hδ,h⟩ := Trace.full_mixed hν
  refine ⟨δ,hδ,?_⟩
  intro A _ _ _ _ b r η κ α D hb hη hκ hα hD a W
  obtain ⟨C,hC,J,hh⟩ := h b hb r hη hκ hα hD
  obtain ⟨U,H,hU,hu⟩ := Opening.sizes hC J a one_pos
  have h₀ := zero_lt_one.trans_le hC
  refine ⟨C,h₀,max W U,le_max_left _ _,J+H,?_⟩
  filter_upwards [hh,hu,close_to_zero one_pos] with d hh hu hd
  obtain ⟨j,K,hK,hj,hf⟩ := hh
  have hl := log_large hd.1 hd.2.le
  have hj₀ : (j:ℝ) ≤ C*(1-log d)^J := by
    refine le_trans ?_ hj
    exact_mod_cast (show j ≤ (2*j+1)^3 from
      (by omega : j ≤ 2*j+1).trans (le_self_pow₀ (by omega) (by decide)))
  have hs := hu _ hj₀
  have h₁ : C*(1-log d)^J ≤ max W U*(1-log d)^(J+H) :=
    mul_le_mul (hU.trans (le_max_right _ _)) (pow_le_pow_right₀ hl (Nat.le_add_right _ _))
      (pow_nonneg (zero_le_one.trans hl) _) ((h₀.le.trans hU).trans (le_max_right _ _))
  have h₂ : U*(1-log d)^H ≤ max W U*(1-log d)^(J+H) :=
    mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ hl (Nat.le_add_left _ _))
      (pow_nonneg (zero_le_one.trans hl) _) ((h₀.le.trans hU).trans (le_max_right _ _))
  refine ⟨K,hK,?_⟩
  intro p q hp hq hm
  obtain ⟨N,k,hN,hk⟩ := hf p q hp hq
  exact ⟨p,q,K,j,k,N,rfl,rfl,hN.trans (mul_le_mul_of_nonneg_right h₁
    (Real.rpow_nonneg hd.1.le _)),hk,fun i hi =>
      (hs.moment (hm i hi)).trans (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _))⟩

end Source

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
