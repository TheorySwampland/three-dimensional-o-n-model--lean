module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Later
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Tested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Stable

/-! The exterior comparison survives every change of measuring plane
with the same macroscopic position. Smooth at a strictly earlier plane
before comparing the two Gibbs transfer times. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Detection.Mixing (borel Priced Tested transition borel_pow)
open Detection.Positive.Cross (Frame stepped previous transition_stable)
open Selection.Threshold (Fiber)
open scoped InnerProductSpace

variable {ι : Type*} {l : Filter ι} {N p q r : ι → ℕ} {s t A U : ℝ}
    {X : ι → Observable} {P : Fiber} {C : Frame P l} {T : P.E →L[ℝ] P.E}

theorem stable (ht : Current.BoundedTwist) (hn : Tendsto N l atTop)
    (hs : 0 < s) (h₉ : 9*s < t) (hr : Tendsto (fun i => (r i:ℝ)/N i) l (𝓝 s))
    (hp : Tendsto (fun i => (p i:ℝ)/N i) l (𝓝 t))
    (hq : Tendsto (fun i => (q i:ℝ)/N i) l (𝓝 t))
    (hu : 0 < U) (hx : Priced l r X U) :
    Tendsto (fun i => dist (borel (p i) (X i)) (borel (q i) (X i))) l (𝓝 0) := by
  have h₂ : ∀ᶠ i in l, 2 ≤ r i := by
    filter_upwards [stepped hs (previous hn hs hr)] with i hi
    omega
  have hb : ∀ᶠ i in l, 8*r i < 9*r i := h₂.mono fun i hi => by omega
  obtain ⟨B,_,hB⟩ := hx.bound ht h₂ hb hu
  have h₀ : Tendsto (fun i => (↑(9*r i:ℕ):ℝ)/N i) l (𝓝 (9*s)) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc] using hr.const_mul (9:ℝ)
  obtain ⟨h₁,h₃⟩ := time_order hn h₀ hp h₉
  obtain ⟨h₄,h₅⟩ := time_order hn h₀ hq h₉
  refine (transition_stable hn (sub_pos.mpr h₉) h₃ h₅ hB).congr' ?_
  filter_upwards [hx,h₁,h₄] with i hi hi' hi''
  have hh : DependsOn (X i) (Stiffness.Markov.lower 2 (↑(9*r i:ℕ):ℤ)) :=
    hi.2.1.mono fun _ he => (((Pressure.box_mem_iff _ _).mp he 2).2).trans
      (Int.ofNat_le.mpr (by omega))
  rw [← borel_pow hi.1 hh,← borel_pow hi.1 hh,
    Nat.add_sub_of_le hi'.le,Nat.add_sub_of_le hi''.le]

theorem change_plane [CompleteSpace P.E] (h : Tested C T r p A)
    (ht : Current.BoundedTwist) (hn : Tendsto N l atTop)
    (hs : 0 < s) (h₉ : 9*s < t) (hr : Tendsto (fun i => (r i:ℝ)/N i) l (𝓝 s))
    (hp : Tendsto (fun i => (p i:ℝ)/N i) l (𝓝 t))
    (hq : Tendsto (fun i => (q i:ℝ)/N i) l (𝓝 t)) :
    Tested C T r q A := by
  obtain ⟨Z,hZ,h⟩ := h
  refine ⟨Z,hZ,fun X U hu hx z hz ε he => ?_⟩
  have hb := (stable ht hn hs h₉ hr hp hq hu hx).mul (C.norm z)
  rw [zero_mul] at hb
  have hd := half_pos he
  filter_upwards [h X U hu hx z hz _ hd,hb.eventually_le_const hd] with i hi hi'
  have hh := abs_sub_le (⟪borel (q i) (X i),C.lift i z⟫_ℝ)
    (⟪borel (p i) (X i),C.lift i z⟫_ℝ) 0
  rw [sub_zero,sub_zero,← inner_sub_left] at hh
  rw [dist_comm,dist_eq_norm] at hi'
  exact hh.trans ((add_le_add ((abs_real_inner_le_norm ..).trans hi') hi).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion
