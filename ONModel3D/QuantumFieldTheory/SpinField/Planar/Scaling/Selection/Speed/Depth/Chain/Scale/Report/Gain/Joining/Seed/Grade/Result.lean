module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Grade.Visit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! One uniform bound for the fixed-record price and the raw-wall
hit in every mixed grade. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Grade

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory
open Finset StatisticalMechanics NonGaussian Carrier
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open Reflect.Trial (key samples)
open Recovery.Layer.Band (domain)
open Tier (mix)
local notation "Ω" => SpinConfiguration 2
local notation "Check" => Stress.Fixed.Gap.Report.Test

variable {F C : Type} [Fintype F] [Fintype C] [Nonempty F] [Nonempty C]
    {L N t : ℕ} {i : Site} {T : Finset Site} {S : Set Site}
    {P : Sensor F 0 L} {Q : Sensor C 0 L} {ν : ProbabilityMeasure Ω}

variable [MeasurableSpace F] [MeasurableSpace C] [MeasurableSingletonClass F]
    [MeasurableSingletonClass C] {p : Reference.Letters (F × C)}
    {Z : Word (F × C) N × Ω → ℝ} {B : ℝ}

open Shield.Raw (Draw Reading Evidence Weight Probe)

variable {U Y : Type} [MeasurableSpace U] [MeasurableSpace Y] [Fintype Y]
    [MeasurableSingletonClass Y] {Λ : Finset Site} {w : Weight Λ Y}
    {u : Probe Λ Y} {d : Evidence Y}


def Price (ν : ProbabilityMeasure Ω) (δ₀ A c : ℝ) : Prop :=
  ∀ {F C : Type} [Fintype F] [Fintype C] [Nonempty F] [Nonempty C]
    [MeasurableSpace F] [MeasurableSpace C] [MeasurableSingletonClass F]
    [MeasurableSingletonClass C] {L N t : ℕ} {i : Site} {T : Finset Site} {S : Set Site}
    {P : Sensor F 0 L} {Q : Sensor C 0 L} {p : Reference.Letters (F × C)}
    {U Y : Type} [Nonempty U] [MeasurableSpace U] [StandardBorelSpace U]
    [MeasurableSpace Y] [Fintype Y] [MeasurableSingletonClass Y] {Λ : Finset Site}
    {w : Weight Λ Y} [IsProbabilityMeasure w.law] {u : Probe Λ Y} {d : Evidence Y},
    Visit ν p P Q S i T t N w u d U →
    u.known.Adds d → (mix P Q S).Records ν (words p N) →
    (mix P Q S).Small N (StatisticalMechanics.move i (domain t)) δ₀ →
    16 ≤ t → StatisticalMechanics.move i (box t) ⊆ T → T ⊆ box N →
    (∫ y, u.read.distance (w.posterior d y) (w.posterior u.known y) ∂w.law) ≤
      2 * (A*(1+(t:ℝ))^2*Real.exp (-(c*t)))

theorem uniform (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ₀ A c : ℝ, 0 < δ₀ ∧ 0 < A ∧ 0 < c ∧ Price ν δ₀ A c := by
  obtain ⟨δ₀,A,c,hd,hA,hc,hu⟩ := Grade.compare hν
  refine ⟨δ₀,A,c,hd,hA,hc,?_⟩
  intro F C _ _ _ _ _ _ _ _ L N t i T S P Q p U Y _ _ _ _ _ _ Λ w _ u d a h hr hs ht hT hN
  obtain ⟨Z,⟨B,hz⟩,hm,hc⟩ := hu hr hs ht hT hN
  have hi : i ∈ T := hT (Reflect.Trial.in_window.mpr fun _ => by simp)
  exact (a.bound hν h hz hc hi).trans (mul_le_mul_of_nonneg_left hm zero_le_two)

variable [Nonempty U] [StandardBorelSpace U] [IsProbabilityMeasure w.law]
    [MeasurableSpace.CountableOrCountablyGenerated (Draw Λ Y) (Draw Λ Y)] {δ₀ A c θ : ℝ}

theorem Price.hit (h : Price ν δ₀ A c) (a : Visit ν p P Q S i T t N w u u.wall U)
    (he : u.ref = w) (hr : (mix P Q S).Records ν (words p N))
    (hs : (mix P Q S).Small N (StatisticalMechanics.move i (domain t)) δ₀)
    (ht : 16 ≤ t) (hT : StatisticalMechanics.move i (box t) ⊆ T) (hN : T ⊆ box N)
    (hθ : 0 < θ) :
    (∫ y, u.hit θ y ∂w.law) ≤ 8/θ * (A*(1+(t:ℝ))^2*Real.exp (-(c*t))) := by
  have hb := h a (Evidence.left _ _) hr hs ht hT hN
  have hi := u.bounded_hit θ
  have hd := u.read.bounded_distance (P := w.posterior u.wall) (Q := w.posterior u.known)
  have hu : (∫ y, θ/4 * u.hit θ y ∂w.law) ≤ 2 * (A*(1+(t:ℝ))^2*Real.exp (-(c*t))) := by
    refine le_trans (integral_mono ((hi.integrable _).const_mul _) (hd.integrable _) ?_) hb
    intro y
    unfold Probe.hit Reading.hit
    rw [he]
    dsimp only
    split
    · next h => rwa [mul_one]
    rw [mul_zero]
    exact hd.lower _
  rw [integral_const_mul] at hu
  rw [div_mul_eq_mul_div,le_div_iff₀ hθ]
  linarith only [hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Grade
end
