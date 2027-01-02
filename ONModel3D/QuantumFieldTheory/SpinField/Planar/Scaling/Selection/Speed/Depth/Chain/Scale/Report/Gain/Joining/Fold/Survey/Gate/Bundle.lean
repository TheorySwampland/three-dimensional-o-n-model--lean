module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Record

/-! Choose one candidate list per shell. All resulting observations are products on a single sample, even when local grids have different types. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate

open Finset MeasureTheory Function
open Frontier (Bounded reading moment alarm bounded_alarm bounded_reading alarm_mul total)
open Precision.Portion (Moment)
open scoped Classical

variable {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Ω → ℝ} {b δ : ℝ}

structure Bundle (Ω : Type) [MeasurableSpace Ω] where
  T : Type
  hit : T → Ω → ℝ
  lists : Finset (Finset T)
  q : ℝ
  gain : 0 ≤ q
  bounded : ∀ i, Bounded (hit i)

namespace Bundle

def score (u : Bundle Ω) := alarm u.lists u.hit

def read (u : Bundle Ω) (J : Finset u.T) := reading J u.hit

def price (u : Bundle Ω) (J : Finset u.T) := u.q ^ J.card

theorem unit (u : Bundle Ω) : Bounded u.score := bounded_alarm u.bounded _

theorem range (u : Bundle Ω) (J : Finset u.T) : Bounded (u.read J) :=
  bounded_reading fun i _ => u.bounded i

end Bundle

abbrev Pick (B : I → Bundle Ω) := ∀ i, Finset (B i).T

def picked (B : I → Bundle Ω) (s : Finset I) (W : Ω → ℝ) (t : Pick B) (x : Ω) :=
  W x * ∏ i ∈ s, (B i).read (t i) x

def Test (μ : Measure Ω) (B : I → Bundle Ω) (s : Finset I) (W : Ω → ℝ) (b : ℝ) :=
  ∀ t : Pick B, (∀ i ∈ s, t i ∈ (B i).lists) →
    (∫ x, picked B s W t x ∂μ) ≤ b * ∏ i ∈ s, (B i).price (t i)

variable {B : I → Bundle Ω} {s : Finset I} {i : I}

theorem Test.step (h : Test μ B (insert i s) W b) (hi : i ∉ s)
    (J : Finset (B i).T) (hJ : J ∈ (B i).lists) :
    Test μ B s (fun x => (B i).read J x * W x) ((B i).price J * b) := by
  intro t ht
  let u : Pick B := update t i J
  have hu : ∀ j ∈ insert i s, u j ∈ (B j).lists := by
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · rwa [show u j = J by unfold u; rw [update_self]]
    simpa only [u,update_of_ne (ne_of_mem_of_not_mem hj hi)] using ht j hj
  have hp : (∏ j ∈ s, (B j).price (u j)) = ∏ j ∈ s, (B j).price (t j) :=
    prod_congr rfl fun j hj => by rw [show u j = t j from update_of_ne
      (ne_of_mem_of_not_mem hj hi) J t]
  have he (x : Ω) : (∏ j ∈ s, (B j).read (u j) x) = ∏ j ∈ s, (B j).read (t j) x :=
    prod_congr rfl fun j hj => by simp only [u,update_of_ne (ne_of_mem_of_not_mem hj hi)]
  have hq := h u hu
  simp only [picked,prod_insert hi,hp,he,show u i = J from update_self ..] at hq
  simp only [picked,mul_assoc,mul_left_comm ((B i).read J _),mul_left_comm ((B i).price J)]
  exact hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate
end
