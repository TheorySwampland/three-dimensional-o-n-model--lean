module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Result
import Mathlib.Tactic.Linarith

/-! Choose the common pressure and magnetic calibration neighborhood, stable under further restriction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp}

def exposure (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) :=
  (Equator.Quiet.Profile.cut hν hS 512).choose

def Well (s : Scene hν hS hp) :=
  ∃ K > (0:ℝ), ∃ N : ℕ, ∀ t ≥ (0:ℝ), N ≤ Equator.Quiet.Profile.width t →
    (∀ y ∈ Icc t (t+2), series ν S p y ∈ s.O) →
    (∀ r ≥ Equator.Quiet.Profile.width t, series ν S p (log r) ∈ s.O → Good ν (exposure hν hS) K r) ∧
      ∀ l ∈ Icc 0 (log 2), Steady ν (t+l)

theorem Well.narrow (h : Well s) (V : Set (FieldLaw 2)) (ho : IsOpen V) (hv : s.F ⊆ V) :
    Well (s.narrow V ho hv) := by
  obtain ⟨K,hK,N,hh⟩ := h
  refine ⟨K,hK,N,fun t ht hN he => ?_⟩
  have hc := s.narrow_subset (ho := ho) (hv := hv)
  have hm := hh t ht hN (fun y hy => hc (he y hy))
  exact ⟨fun r hr hq => hm.1 r hr (hc hq),hm.2⟩

theorem near (s : Scene hν hS hp) :
    ∃ (V : Set (FieldLaw 2)) (ho : IsOpen V) (hv : s.F ⊆ V), Well (s.narrow V ho hv) := by
  have hc : IsCompact s.F := (quiet_family hν hS hp s.ready).2.1
  have he : 0 < exposure hν hS := (Equator.Quiet.Profile.cut hν hS 512).choose_spec.1
  obtain ⟨K,hK,O₁,h₁,hv₁,M₁,hc₁⟩ := pressure hν hS hp s.primary hc he
  obtain ⟨O₂,h₂,hv₂,M₂,hc₂⟩ := steady hν hS hp s.primary hc
  refine ⟨O₁ ∩ O₂,h₁.inter h₂,subset_inter hv₁ hv₂,K,hK,max M₁ M₂,?_⟩
  intro t ht hm ho
  obtain ⟨hm₁,hm₂⟩ := max_le_iff.mp hm
  constructor
  · intro r hr hx
    apply hc₁ r (hm₁.trans hr)
    rw [law_width ((width_pos t).trans_le hr)]
    exact hx.1.2.1
  intro l hl
  have hh : l ≤ 1 := hl.2.trans ((log_le_sub_one_of_pos two_pos).trans_eq (by norm_num))
  have ha := log_width _ (add_nonneg ht hl.1)
  apply hc₂ _ (hm₂.trans (width_mono (le_add_of_nonneg_right hl.1)))
  rw [law_width (width_pos _)]
  exact (ho _ ⟨by linarith only [ha.1,hl.1],by linarith only [ha.2,hh]⟩).1.2.2

theorem choose (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    ∃ s : Scene hν hS hp, Well s := by
  obtain ⟨s⟩ := scene hν hS hp
  obtain ⟨V,ho,hv,h⟩ := near s
  exact ⟨s.narrow V ho hv,h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole
end
