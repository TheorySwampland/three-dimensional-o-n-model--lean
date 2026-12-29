module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Bootstrap.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Bootstrap.Peak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Half
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Invariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Arm control from a thin flat band in the critical plane

Only the narrow range of straight tests is needed. The price of the
measured slit has a small coefficient, and an additional historical
arm term is absorbed separately on each bounded range. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse.Bootstrap

open MeasureTheory Set Filter Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step Arm.Slot.Step.Jump
open Window.Pulse Arm.Slot Arm.Buffer
open StatisticalMechanics
open NonGaussian (betaChi)
open Plane (entropy)

variable {S : Finset Sweep.Site → ℝ} {Λ : ℕ → Finset Sweep.Site}
    {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {C D K d : ℝ} {v : ℝ → ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem Thin.absorbed (h : Thin S C D v) (hb : Tube.Box S Λ R)
    (ht : TranslationInvariant S) (hc : 0 < C) (hd : 0 < D) (hK : 0 ≤ K)
    (hw : ∀ᵐ ω ∂Sweep.law, Tube.Box.Bound Λ R ω K d)
    (hv : ∀ r > (0:ℝ), 0 ≤ v r) (hm : MonotoneOn v (Ioi 0)) : Absorbed S v :=
  (h.small hb.submod hb.exterior hc.le hv hm).absorbed hb ht
    (by positivity) (by positivity) hK hw hv

theorem plane (hν : IsFreeBoundaryState betaChi ν)
    (hc : 0 < C) (hd : 0 < D) (hv : ∀ r > (0:ℝ), 0 ≤ v r)
    (hm : MonotoneOn v (Ioi 0)) (h : Thin (entropy ν) C D v) :
    Absorbed (entropy ν) v := by
  obtain ⟨_,_,hK,_,hw⟩ := Prior.rectangle
  have ht := (Plane.strip hν).translate
  have hb := Plane.box hν
  have hj := h.small hb.submod hb.exterior hc.le hv hm
  exact absorb hb ht hK hw hv (hj.tips hb ht (by positivity) (by positivity) hv)
    (hj.slit hb ht Arm.Opening.Guard.narrow_layer (by positivity) (by positivity) hv)

theorem controlled (hν : IsFreeBoundaryState betaChi ν)
    (hc : 0 < C) (hd : 0 < D) (hv : ∀ r > (0:ℝ), 0 ≤ v r)
    (hm : MonotoneOn v (Ioi 0))
    (h : Thin (entropy ν) C D (fun r => peak (entropy ν) r + v r)) :
    Absorbed (entropy ν) v := by
  have hs := Plane.strip hν
  have h₁ := plane hν hc hd (fun r hr => add_nonneg (peak_nonneg hs hr) (hv r hr))
    ((peak_mono hs).add hm) h
  exact h₁.reduce hs hv hm zero_le_one fun _ _ => by
    rw [one_mul,add_assoc]
    exact le_add_of_nonneg_left zero_le_one

theorem one (hν : IsFreeBoundaryState betaChi ν)
    (hc : 0 < C) (hd : 0 < D) (hv : ∀ r > (0:ℝ), 0 ≤ v r)
    (hm : MonotoneOn v (Ioi 0))
    (h : ∀ r ≥ D, ∀ e > (0:ℝ), e ≤ r/1000 →
      Flat.one (entropy ν) (6*r/5) (4*r) r e ≤
        C*(1+(peak (entropy ν) (8*r/5)+v (8*r/5)))*√(e/r)) :
    Absorbed (entropy ν) v := by
  refine controlled hν (by positivity : 0 < 2*C) hd hv hm ?_
  intro E hr he ht hD
  have hs : E.e ≤ E.R / 1000 := by
    linarith only [(div_le_iff₀ hr).mp ht]
  rw [Flat.reading_eq (Plane.strip hν).translate (by linarith only [hr,hs])]
  exact (mul_le_mul_of_nonneg_left (h _ hD _ he hs) zero_le_two).trans_eq
    (by rw [← mul_assoc,← mul_assoc])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse.Bootstrap
end
