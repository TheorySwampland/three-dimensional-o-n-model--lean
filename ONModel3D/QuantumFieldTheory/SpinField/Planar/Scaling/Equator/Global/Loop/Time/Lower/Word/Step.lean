module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Word.Long
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Word.Short
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Dyadic.Power
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One finite straight-arm comparison per dyadic length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Word

open UniqueCFT.Entropy.PulseWord
open UniqueCFT.Entropy.PulseWord.Path

variable {d : Path → Path → ℝ} {I : Path → ℝ} {e : ℝ → ℝ} {h b : ℝ}

open Set Real

/-- A fixed schedule. The arm limit need only dominate the straight
contact along multiples of the given four-stroke length. -/
structure Schedule (d : Path → Path → ℝ) (I : Path → ℝ)
    (e : ℝ → ℝ) (h b E : ℝ) : Prop where
  merge : MergeLaw d
  replace : Local (net d I)
  growth : Growth (net d I ∘ pulses)
  flat : ∀ m, I (flats m) = 0
  cuts : Cuts d e h
  extend : ∀ u p q v : Path, d p q ≤ d (u ++ p) (q ++ v)
  single : ∀ p ∈ ({first,second} : Set Path), |I p| ≤ E
  pair : ∀ p ∈ ({first,second} : Set Path), ∀ q ∈ ({first,second} : Set Path),
    |I (p ++ q)| ≤ E
  cap : Cap I h b

theorem Schedule.bound {E : ℝ} (hs : Schedule d I e h b E) (hh : 0 < h)
    (he : ∀ u > (0:ℝ), 0 ≤ e u) :
    0 ≤ e (4*h) / (4*h) + 6*(e (4*h)/(4*h) - e (8*h)/(8*h)) + 10*E/(4*h) + b := by
  have h₁ := compare hs.merge hs.replace hs.growth hs.flat hs.cuts hh he hs.cap
  have h₂ := short hs.merge hs.replace (hs.flat 1) (hs.flat 2)
    hs.extend hs.single hs.pair
  have h₃ : d [.flat] [.flat] ≤ e (4*h) + e (4*h) - e (8*h) := by
    have h := hs.cuts 1 (by decide)
    norm_num [flats] at h
    exact h
  refine h₁.trans ?_
  field_simp
  rw [mul_comm h 8]
  linarith only [h₂,h₃]

def Step (α z : ℝ) (e : ℝ → ℝ) (A h : ℝ) : Prop :=
  ∀ ε ∈ Ioo (0:ℝ) (1/8), ∃ (d : Path → Path → ℝ) (I : Path → ℝ),
    Schedule d I e h (-z + A*ε^((1-α)/2)) (h*A*(h^(1-α) * ε^(-1-α)))

theorem Step.bound {α z A : ℝ} (hs : Step α z e A h)
    (ha : α ∈ Ioo (0:ℝ) (1/64)) (hh : h ∈ Ioc (0:ℝ) (1/128))
    (hA : 0 ≤ A) (he : ∀ u > (0:ℝ), 0 ≤ e u) :
    z ≤ e (4*h) / (4*h) + 6*(e (4*h)/(4*h) - e (8*h)/(8*h)) + 5*A*h^(1/5:ℝ) := by
  obtain ⟨ε,hε,hp⟩ := balance ha hh
  obtain ⟨d,I,hd⟩ := hs _ hε
  have hu := hd.bound hh.1 he
  rw [show 10*(h*A*(h^(1-α) * ε^(-1-α)))/(4*h) =
      (5/2)*A*(h^(1-α) * ε^(-1-α)) by
      have h₀ := hh.1
      field_simp
      ring] at hu
  linarith only [hu, mul_le_mul_of_nonneg_left hp hA,
    mul_nonneg hA (rpow_nonneg hε.1.le ((1-α)/2))]

end Word

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
