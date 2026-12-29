module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Eighth
import Mathlib.Tactic.Linarith

/-! The two angular tails are integrated against the same physical profile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo

open MeasureTheory Filter Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open StatisticalMechanics
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p x : ℝ}

open UniqueCFT.Selection UniqueCFT.Selection.Loop
open Window.Pulse

def bill (S : Finset Sweep.Site → ℝ) (α C p x t : ℝ) :=
  let Z := smooth α (signal S (cap p (exp x))) t
  C * (8*p*(exp x)^(1/8:ℝ) * (1 + smooth α (Tube.arm S 1) t) +
    10000*p*Z + (exp x)^(1/12:ℝ)*Z)

/-- Both single-shoulder estimates will be used in the same form. -/
def Paid (S : Finset Sweep.Site → ℝ) (α C p x : ℝ) (d : ℝ → ℝ) (t : ℝ) : Prop :=
  Weighted α (fun u => mix p (fun b => error S (d b) u) x) t ∧
    smooth α (fun u => mix p (fun b => error S (d b) u) x) t ≤ bill S α C p x t

variable {α δ C : ℝ} {d : ℝ → ℝ}

theorem Local.paid (h : Local (entropy ν) α δ C) (hν : IsFreeBoundaryState betaChi ν)
    (ha : 0 < α) (hC : 0 ≤ C) (hp : 0 < p) (hx : exp x ≤ δ) (hx' : exp x ≤ 1)
    (hd : Local.admissible d) (hm : Measurable d)
    (hf : ∀ θ > 0, mix p (fun b => far (d b) θ) x ≤ 10000*p*cap p (exp x) θ)
    (hn : ∀ θ > 0, mix p (fun b => near (d b) θ) x ≤ (exp x)^(1/12:ℝ)*cap p (exp x) θ)
    (t : ℝ) : Paid (entropy ν) α C p x d t := by
  obtain ⟨hw,hi,he⟩ := h.commute hν ha hC hp hx hx' hd hm t
  refine ⟨hw,?_⟩
  rw [he]
  have hfar (b : ℝ) (hb : b ∈ Ioc 0 1) (θ : ℝ) (hθ : θ ∈ Ioo 0 (π/2)) :
      0 ≤ far (d b) θ := by
    unfold far
    split
    · exact div_nonneg (hd.mem hb).1.le hθ.1.le
    exact le_rfl
  have hnear (b : ℝ) (_ : b ∈ Ioc 0 1) (θ : ℝ) (hθ : θ ∈ Ioo 0 (π/2)) :
      0 ≤ near (d b) θ := by
    unfold near
    split
    · exact rpow_nonneg hθ.1.le _
    exact le_rfl
  obtain ⟨h₁,h₁'⟩ := panel (f := fun b => far (d b)) hν ha hp hx'
    (far_measurable (hm.comp measurable_fst) measurable_snd)
    (fun _ hb _ hθ => far_bound (hd.mem hb) hθ) hfar (fun _ hθ => hf _ hθ.1) t
  obtain ⟨h₂,h₂'⟩ := panel (f := fun b => near (d b)) hν ha hp hx'
    (near_measurable (hm.comp measurable_fst) measurable_snd)
    (fun _ hb _ hθ => near_bound (hd.mem hb) hθ) hnear (fun _ hθ => hn _ hθ.1) t
  let A := 1 + smooth α (Tube.arm (entropy ν) 1) t
  have hA : 0 ≤ A := add_nonneg zero_le_one (arm_nonneg hν ha t)
  obtain ⟨h₃,h₃'⟩ := eighth hp (exp_pos x)
  have hv := h₃.mul_const A
  refine (integral_mono_ae hi (((hv.add h₁).add h₂).const_mul C) ?_).trans ?_
  · filter_upwards [Potential.Power.support p] with z hz
    have hb := time_aperture hx hz
    have hu := (h _ (hd.mem hb) t).2
    have hpow := rpow_le_rpow (hd.mem hb).1.le (hd _ hb.1).2 (by norm_num : (0:ℝ) ≤ 1/8)
    exact hu.trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hpow hA) le_rfl) le_rfl) hC)
  rw [integral_const_mul,integral_add' (hv.add h₁) h₂,integral_add' hv h₁,integral_mul_const]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_right h₃' hA) h₁') h₂') hC

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo
end
