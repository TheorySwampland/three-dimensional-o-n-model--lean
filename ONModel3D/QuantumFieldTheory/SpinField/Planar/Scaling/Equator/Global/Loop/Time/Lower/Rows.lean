module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Late
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Strip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Dyadic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Dyadic.Arm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The measured moving-radius limits reduce the problem to one dyadic recursion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

open Filter MeasureTheory Set Real StatisticalMechanics
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open NonGaussian (betaChi)
open Plane (entropy)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α p M C : ℝ}

open Window.Pulse

/-- The strip limit is the same under every movement of the physical
radius. Its existence follows from the measured convex strip bound. -/
def StripLimit (S : Finset Sweep.Site → ℝ) (t : ℕ → ℝ) (U : Ultrafilter ℕ) (s z : ℝ) : Prop :=
  ∀ x : ℕ → ℝ, Tendsto x U (𝓝 s) → Tendsto (fun i => pairLog S (t i + x i)) U (𝓝 z)

/-- Arm lengths are expressed in units of the sampling radius.
All positive lengths use the same ultrafilter. -/
def ArmLimit (S : Finset Sweep.Site → ℝ) (t : ℕ → ℝ) (U : Ultrafilter ℕ)
    (x : ℕ → ℝ) (e : ℝ → ℝ) : Prop :=
  ∀ {v : ℝ}, 0 < v → ∀ w : ℕ → ℝ, Tendsto w U (𝓝 v) →
    Tendsto (fun i => Tube.arm S (w i) (t i + x i)) U (𝓝 (e v))

/-- A common physical realization is used only through its finite
comparisons, for all choices of the moving radius and limiting arms. -/
def Rows (S : Finset Sweep.Site → ℝ) (α p M C : ℝ)
    (P : ℝ → (ℝ → ℝ) → ℝ → Prop) : Prop :=
  ∀ t : ℕ → ℝ, Tendsto t atTop atTop →
    (∀ i, smooth α (Solo.signal S (Solo.q p 1)) (t i) ≤ M) →
    ∃ (τ : ℕ → ℕ) (U : Ultrafilter ℕ), ∀ᵐ s,
      ∀ z : ℝ, StripLimit S (t ∘ τ) U s z →
      ∀ x : ℕ → ℝ, Tendsto x U (𝓝 s) →
      ∀ e : ℝ → ℝ, ArmLimit S (t ∘ τ) U x e → P z e (C * exp (α * |s|))

def Recursion (h₀ z : ℝ) (e : ℝ → ℝ) (A : ℝ) : Prop :=
  ∀ n : ℕ, let h : ℝ := (1/2:ℝ)^n; h ≤ h₀ → z ≤ e (4*h) / (4*h) + 6*(e (4*h) / (4*h) - e (8*h) / (8*h)) +
             A * h ^ (1/5:ℝ)

theorem moving_of (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α)
    {h₀ : ℝ} (hh : 0 < h₀) (hr : Rows (entropy ν) α p M C (Recursion h₀)) :
    ∃ D, Moving (entropy ν) α p M D := by
  obtain ⟨L,hl,hd⟩ := Bound.pair hν
  obtain ⟨K,hk,hdya⟩ := dyadic hh
  let B := max L C
  have hb : 0 ≤ B := hl.trans (le_max_left ..)
  refine ⟨K*B+1,fun t ht hp => ?_⟩
  obtain ⟨τ,U,hs⟩ := hr t ht hp
  refine ⟨τ,U,?_⟩
  filter_upwards [hs] with s hs
  obtain ⟨z,hz⟩ := strip_limit hν (t ∘ τ) U s
  have hz₀ : z ≤ L := le_of_tendsto (hz (fun _ => s) tendsto_const_nhds)
    (.of_forall fun i => (hd _).2)
  have hA := exp_pos (α*|s|)
  have h₁ : z ≤ B*exp (α*|s|) :=
    (hz₀.trans (le_max_left L C)).trans
      (le_mul_of_one_le_right hb (one_le_exp_iff.mpr (by positivity)))
  intro x hx v hv
  obtain ⟨e,he,hm,hf⟩ := arm_limit hν (fun i => t (τ i) + x i) U
  have hs' : Recursion h₀ z e (C * exp (α*|s|)) := hs z hz x hx e hf
  have hvr := rpow_pos_of_pos hv.1 (1/8:ℝ)
  have h₀v := hdya (q := fun u => e u / u) (mul_nonneg hb hA.le) h₁
    (fun u hu => div_nonneg (he u hu) hu.le) hm (by
      intro n _ h
      exact (hs' n h).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right L C) hA.le)
          (rpow_nonneg (by positivity) _)))) v hv

  have hlt : z - e v / v < (K*B+1)*exp (α*|s|)*v^(1/8:ℝ) := by
    exact h₀v.trans_lt (by linarith only [mul_pos hA hvr])
  have hh' := (hz x hx).sub ((hf hv.1 (fun _ => v) tendsto_const_nhds).div_const v)
  have hb' := (((hx.abs.const_mul α).rexp).const_mul (K*B+1)).mul_const (v^(1/8:ℝ))
  exact (hh'.eventually_lt hb' hlt).mono (fun _ hi => hi.le)

theorem late_of_rows (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α)
    {h₀ : ℝ} (hh : 0 < h₀) (hr : Rows (entropy ν) α p M C (Recursion h₀)) :
    Late (entropy ν) α p M := by
  obtain ⟨_,h⟩ := moving_of hν ha hh hr
  exact late_of hν ha h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
