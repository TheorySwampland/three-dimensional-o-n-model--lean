module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal.Rescale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal

open Critical Filter MeasureTheory NonGaussian Stress Stress.Fixed
open Stress.Fixed.Gap.Report (window)
open Equator.Rigid (normalizedLaw axialUnit axialUnit_limit Growth)
open QFTInfra.Foundation
open scoped Topology

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {m : ℕ} {B M T R : ℝ} {r s : ℕ → ℕ}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing} {Q : FieldLaw 2}
    {noise : ProbabilityMeasure ℝ} {u : ℕ → Fin m → ℝ}

private theorem window_bound (hs : ∀ᶠ i in atTop, 8 * r i ≤ s i)
    (ht : ∀ᶠ i in atTop, (a i).val * (s i : ℝ) = T) :
    ∀ᶠ i in atTop, ∀ x ∈ window 256 (s i),
      x ∉ box (8 * r i) ∧ ‖position (a i) x‖ ≤ 512*T := by
  filter_upwards [hs,ht] with i hi he x hx
  obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hx
  refine ⟨fun h => h₂ (Cut.box_subset hi h),?_⟩
  rw [show ‖position (a i) x‖ = (a i).val * ‖x‖ from norm_sample_site _ _,← he]
  refine (mul_le_mul_of_nonneg_left (mem_box_norm.mp h₁) (a i).property.le).trans_eq ?_
  push_cast
  ring

/-- A fixed smooth polynomial bound controls every Borel report of
the true cell-averaged design at every bounded choice of gain. -/
theorem design (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (a i)) atTop (𝓝 Q))
    (hr : Tendsto r atTop atTop) (X : ∀ i, Wall.Test (r i))
    (hx : ∀ᶠ i in atTop, prediction (X i).val (r i) ≤ M)
    (hs : ∀ᶠ i in atTop, 8 * r i ≤ s i) (hT : 0 < T)
    (ht : ∀ᶠ i in atTop, (a i).val * (s i : ℝ) = T)
    (hR : R < 4*T) (hB : 0 ≤ B)
    (h : Polynomial hν S a (fun i => (X i).val) Q R B)
    (d : Match.Design m) (hu : ∀ i j, u i j ∈ Set.Icc (1 : ℝ) 2)
    (hn : noise.toMeasure ≪ volume) :
    Controlled ν (fun i => (X i).val) s noise
      (fun i => d.coeff ν (s i) (u i)) (2*B) := by
  let c := T/d.M
  have hm := zero_lt_one.trans_le d.hM
  have hc : 0 < c := div_pos hT hm
  have he : ∀ᶠ i in atTop, (a i).val * ((s i : ℝ) / d.M) = c := by
    filter_upwards [ht] with i hi
    rw [← mul_div_assoc,hi]
  let v := fun i => Cell.coeff hν d c (a i) (s i) (u i)
  have hw := window_bound hs ht
  have hclose := Cell.close hν d ha hc he hu
  refine transfer (v := v) hν hS hp ha hl hr X hx (fun ε hε =>
    (hclose ε hε).mono fun _ hi j x _ => hi j x) hw hn (mul_nonneg zero_le_two hB) ?_
  obtain ⟨K,_,hk⟩ := Cell.bound hν d ha hc he hu
  refine controlled hν hS hp ha hl hr X hx (K := K)
    (hk.mono fun _ hi j x _ => hi j x) hw hn hB ?_
  obtain ⟨_,_,hscale⟩ := Scale.bound hν d ha hc he hu
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hq : Q ∈ clusterLaws ν S p := ⟨a,ha,hl⟩
  have hv := axialUnit_limit hν hS hp ha hl (hg.unit hν hS hp hq)
  refine h.rescale hS hv (fun i => (X i).property.1) hB (Window.test_compact d c)
    ?_ d.color hscale (Cell.signal (u := u) hν hS d hc he)
  intro j x hx'
  have ht' : c*d.M = T := div_mul_cancel₀ T hm.ne'
  rw [← ht',← mul_assoc] at hR
  exact hR.trans_le ((Window.test_support d hc j hx').1.trans (Collision.norm_le_radius x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal
end
