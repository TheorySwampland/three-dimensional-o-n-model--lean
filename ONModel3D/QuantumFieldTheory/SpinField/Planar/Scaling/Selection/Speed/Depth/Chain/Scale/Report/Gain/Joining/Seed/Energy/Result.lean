module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Rank

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy.Price
import Mathlib.Tactic.Positivity

/-! An exponentially decaying moment bound on opposite faces, in the
actual weighted chart and uniformly in the width of the spin cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy

open MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed.Construction.Mesh.Root
open Block (region index tile)
open Stress.Fixed (IsBoundedObservable)
open Recovery.Letter (Sensor Word)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ENNReal ProbabilityTheory

open Finset
open Real (exp)
open Angle (TruncatesAt)

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {L N t n R : ℕ} {μ : Measure (Word A N × Ω)} [IsProbabilityMeasure μ]
    {P : Sensor A 0 L} {E : ℝ} {a b : Site} {j : Fin 3}

theorem face_loss (ht : TruncatesAt P μ t n E) (hE : 0 ≤ E)
    (hR : b j - a j = R) (hr : t < R) (hb : ∀ i, b i - a i ≤ R)
    (hN : cells a b ⊆ box N) (hn : cells a b ⊆ box n) :
    (∫ q, min 1 |face P a b j q| ∂μ) ≤ (1+(R:ℝ))^3 * (2*E) := by
  have hs : slab a b j (a j) ⊆ cells a b := filter_subset _ _
  refine (mixed_loss ht (hs.trans hn) hN (J := slab a b j (b j)) ?_).trans
    (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hs)).trans (slab_card hb))
      (by positivity))
  intro v hv w hw h
  have hh := (norm_le_pi_norm (w-v) j).trans (Draw.window_eq.mp h)
  rw [Pi.sub_apply,(mem_filter.mp hw).2,(mem_filter.mp hv).2,hR] at hh
  have : (R:ℝ) ≤ (t:ℝ) := by simpa using hh
  exact hr.not_ge (Nat.cast_le.mp this)

variable {ν : ProbabilityMeasure Ω} {κ C H d : ℝ} {k : ℕ}

theorem face_decay (hν : IsFreeBoundaryState betaChi ν) (hk : 1 ≤ k)
    (hκ : 0 < κ) (hκ' : κ ≤ 1) (C : ℝ) (hH : 0 ≤ H) (hd : 0 < d) :
    ∃ M > (0:ℝ), ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {L N n t R : ℕ} {P : Sensor A 0 L} {μ : Measure (Word A N × Ω)} [IsProbabilityMeasure μ]
      {a b : Site} {j : Fin 3},
      Carrier.Floor P κ → Density ν μ L (n+1) (exp (volume R*C)) →
      TruncatesAt P μ t n (H*exp (-(d*R))) →
      b j - a j = R → 2 ≤ R → t < R → (∀ i, b i - a i ≤ R) →
      cells a b ⊆ box N → cells a b ⊆ box n →
      Integrable (fun q => |face P a b j q|^k) μ ∧
        (∫ q, |face P a b j q|^k ∂μ) ≤ M * exp (-(d/4*R)) := by
  obtain ⟨B,_,hs⟩ := growth hν
  obtain ⟨M,hM,hm⟩ := decay B (2*k) κ C H hH hd
  refine ⟨M,hM,?_⟩
  intro A _ _ _ _ L N n t R P μ _ a b j hp hw ht hR hr hlen hb hN hn
  have h₁ := face_loss ht (by positivity) hR hlen hb hN hn
  have h₂ := face_moment (by omega : 1 ≤ 2*k) hκ hp hκ' hw hs hR hr hb hN hn
  have h₃ := moment_small (face_measurable hR hr hN) hk h₂.1
  exact ⟨h₃.1,h₃.2.trans ((mul_le_mul (Real.sqrt_le_sqrt h₁) (Real.sqrt_le_sqrt h₂.2)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans (hm R))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy
end
