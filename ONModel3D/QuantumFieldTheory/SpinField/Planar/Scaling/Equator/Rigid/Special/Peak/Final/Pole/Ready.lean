module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Scene
import Mathlib.Tactic.Linarith

/-! Obtain all annular bounds from a single deep interval of the visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp}


theorem Well.ready (h : Well s) :
    ∃ K > (0:ℝ), ∃ N : ℕ, ∀ t ≥ (0:ℝ), N ≤ Equator.Quiet.Profile.width t →
      ∀ x ≥ (2:ℝ), (∀ y ∈ Icc t (t+x+1), series ν S p y ∈ s.O) →
        Equator.Quiet.Profile.Ready ν (exposure hν hS) K t (exp x) := by
  obtain ⟨K,hK,N,hc⟩ := h
  refine ⟨K,hK,N,fun t ht hN x hx hm => ?_⟩
  have hk := hc t ht hN fun y hy => hm y ⟨hy.1,hy.2.trans (by linarith only [hx])⟩
  refine ⟨fun r hr hl => hk.1 r hr (hm _ ?_),hk.2⟩
  have hwl := log_width t ht
  have hwp : (0:ℝ) < Equator.Quiet.Profile.width t := Nat.cast_pos.mpr (width_pos _)
  have hlow := log_le_log hwp (Nat.cast_le.mpr hr : (Equator.Quiet.Profile.width t:ℝ) ≤ r)
  have hup := log_le_log (hwp.trans_le (Nat.cast_le.mpr hr)) hl
  rw [log_mul (exp_pos _).ne' hwp.ne',log_exp] at hup
  exact ⟨hwl.1.trans hlow,by linarith only [hup,hwl.2]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole
end
