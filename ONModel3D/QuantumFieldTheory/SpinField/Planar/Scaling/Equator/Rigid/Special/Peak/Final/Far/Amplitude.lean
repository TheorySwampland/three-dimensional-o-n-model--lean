module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose all field bounds uniformly in the width of the translated window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source Source.Tail
open Price (Paid)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Frame} {z : Site}
    {f g : Point 2 → ℝ} {X Y : Observable}
    {A B C D H J K L M N R T U a b d k p q s u v w ε : ℝ}

open Source.Insertion (cov)
open Source.Expansion (Series Family measured affine)
open Equator.Quiet.Profile.Insertion (Pricing)
variable {P : Pricing F.ν B} {V W : Family}

open Transport.Gradient (Input fee)
open Expansion (Schedule bill actual corrected)
variable {x l t r : ℝ} {ω : Point 2 → ℝ} {S : Schedule F.ν B}

open Source.Lattice (Units scalePrice stretch lengthCost sourcePrice fieldCost chartDecay)
open Equator.Quiet.Profile.Insertion (cut cut_mem Edge)
variable {c y p₀ : Point 2} {σ m : ℝ}

structure Control (ν : ProbabilityMeasure (SpinConfiguration 2)) (B C D : ℝ) : Prop where
  field : scalePrice ν B
  price : ∀ t, |codim ν t| ≤ C
  edge : Edge D
  positive : 0 < D

theorem control (hν : IsFreeBoundaryState betaChi ν) : ∃ B C D, Control ν B C D := by
  obtain ⟨B,hb⟩ := Lattice.scale_price hν
  obtain ⟨C,_,hc⟩ := Lattice.codim_bound hν
  obtain ⟨D,hd,he⟩ := Equator.Quiet.Profile.Insertion.edge
  exact ⟨B,C,D,hb,hc,he,hd⟩

def cheap (B C D R : ℝ) :=
  4 ≤ R ∧ 72*R^((1/1000:ℝ)*6) ≤ R ∧
    coefficient B C D*R^((1/1000:ℝ)*20) ≤ R^(1/10:ℝ) ∧
    R^(1/10:ℝ)*2^(17/4:ℝ) ≤ R^(1/8:ℝ)

theorem cheap_atTop (B C D : ℝ) : ∀ᶠ R in atTop, cheap B C D R := by
  filter_upwards [eventually_ge_atTop (4:ℝ),
    absorb (show (1/1000:ℝ)*6 < 1 by norm_num) 72,
    absorb (show (1/1000:ℝ)*20 < 1/10 by norm_num) (coefficient B C D),
    absorb (show (1/10:ℝ) < 1/8 by norm_num) (2^(17/4:ℝ))]
    with R h₁ h₂ h₃ h₄
  rw [rpow_one] at h₂
  exact ⟨h₁,h₂,h₃,by rwa [mul_comm]⟩

structure Chart (F : Frame) (B C D K R t σ L : ℝ) (c : Point 2) : Prop where
  law : IsFreeBoundaryState betaChi F.ν
  data : Control F.ν B C D
  rates : cheap B C D R
  small : K ≤ R^(1/1000:ℝ)
  pass : Units t σ 0 0 K
  start : 0 ≤ t
  size : 1 ≤ L
  center : ‖c‖ ≤ 2

namespace Chart

variable (h : Chart F B C D K R t σ L c)
include h

theorem big : 1 ≤ R := le_trans (by norm_num) h.rates.1

theorem price :
    lengthCost K ≤ R ∧ sourcePrice B K * 3^(17/4:ℝ) ≤ R^(1/10:ℝ) ∧
    fieldCost K B C D * 3^(17/4:ℝ) ≤ R^(1/10:ℝ) := by
  have hc := (abs_nonneg _).trans (h.data.price 0)
  have hd := h.data.positive
  have hp := Lattice.sourcePrice_pos h.data.field.1 h.pass.one
  have hk := zero_lt_one.trans_le (Lattice.lengthCost_one h.pass.one)
  have hf : 0 ≤ fieldCost K B C D := by unfold fieldCost; positivity
  obtain ⟨h₁,h₂⟩ := powers h.big h.pass.one h.small hc hd.le B
  have he := h₂.trans h.rates.2.2.1
  exact ⟨h₁.trans h.rates.2.1,(mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hf)
    (by positivity)).trans he,(mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hp.le)
    (by positivity)).trans he⟩

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far
end
