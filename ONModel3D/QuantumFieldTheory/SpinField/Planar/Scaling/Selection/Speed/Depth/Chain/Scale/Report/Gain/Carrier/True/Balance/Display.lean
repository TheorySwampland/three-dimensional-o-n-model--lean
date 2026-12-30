module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Intermediate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Overlap
import Mathlib.Tactic.Positivity

/-! The receiving law provides a coherent family of histories,
their exact output law, and conditional separation at all radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report Reference StatisticalMechanics
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine group)
open Tier (Route)
open Meet.Taylor (table)
open Real (log)
open scoped Classical

variable {F C A : Type} [Fintype F] [Fintype C] [Fintype A] {V : Finset Site}

open MeasureTheory

variable {U : Type} [Fintype U]

open Critical.Cut (box_subset)
open Real (exp)
open Meet.Reading (Hilbert project)
open Meet.Restart.Layer (translate)
open Recovery.Letter (Sensor)
open Recovery.Layer.Band.Tree (grouped)
open NonGaussian
local notation "Ω" => SpinConfiguration 2

variable {m n N s k : ℕ} {u v z : Site} {ν : ProbabilityMeasure Ω}
    {κ δ d D c C M : ℝ} {p : Marginals F} {K : F → Law U} {b : U → A}
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {hq : ∀ S x, 0 < entries q S x}

structure Display (p : Marginals F) (K : F → Law U) (b : U → A)
    (hq : ∀ S x, 0 < entries q S x) (c C : ℝ) : Prop where
  consistent : Coherent p
  send : ∀ N : ℕ, Image (tape (p N) K) (table q hq (box N)) (terminal (b ∘ Prod.snd))
  shield : ∀ {m n N : ℕ} (h : box n ⊆ box N), 2*m+32 ≤ n →
    Shield (tape (p N) K) (b ∘ Prod.snd) m h (C*exp (-(c*n)))

theorem Display.inner (h : Display p K b hq c C) (hc : 0 < c) (hC : 0 ≤ C)
    (hk : 0 < k) (hs : 16 ≤ s) (hN : 24*s ≤ N) :
    Shield (tape (p N) K) (b ∘ Prod.snd) (6*s)
      (box_subset (by omega : 16*s ≤ N)) (C*exp (-(c*(16*s:ℕ)))) ∧
    C*exp (-(c*(16*s:ℕ))) ≤ ((1+C)*exp (-(c/k*s)))^k := by
  refine ⟨h.shield _ (by omega),le_trans ?_ (root_decay hk hC c s)⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) hc.le))) hC

theorem display (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ₀ > (0:ℝ), ∃ c > (0:ℝ), ∃ C > (0:ℝ),
    ∀ {A U : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype U]
      {L m : ℕ} {P : Sensor A 0 L} {O : Sensor A 0 (combine m L)}
      {p q : Letters A} {κ δ : ℝ} (h : Reported ν p P κ δ) (h' : Reported ν q O κ δ)
      (K : Word A m → Law U) (b : U → A), Homogeneous p → δ ≤ δ₀ →
      Reads (Tier.duo (grouped P m) K) O (b ∘ Prod.snd) →
      Display (blockTable p h.entries_pos m) K b h'.entries_pos c C := by
  obtain ⟨δ₀,C,c,hδ₀,hC,hc,hs⟩ := shield hν
  refine ⟨δ₀,hδ₀,c,hc,C,hC,?_⟩
  intro A U _ _ _ _ L m P O p q κ δ h h' K b hh hδ hr
  refine ⟨fun {_ _ _} hw => block_crop h.entries_pos hh hw m,fun N => ?_,?_⟩
  · rw [block_field h,← field_tape,table_field h']
    exact hr.image ν _
  intro l n N hn hl
  rw [block_field h,← field_tape]
  exact hs hr hn hl fun i hi => (h'.small n (by omega) i hi).trans hδ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
