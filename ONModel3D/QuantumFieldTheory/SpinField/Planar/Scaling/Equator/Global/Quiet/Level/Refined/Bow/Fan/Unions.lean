module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Steps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two growing unions have the same reference diameter,
both in the interval version and in the endpoint version. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan

open Set Real

variable {θ d b u h C : ℝ} {x : ℂ} {z : ℝ × ℝ}

theorem add_mem {v : ℝ} (hv : v ∈ Icc 0 u) : b+v ∈ Icc b (b+u) :=
  ⟨le_add_of_nonneg_right hv.1,add_le_add le_rfl hv.2⟩

theorem sub_mem {v : ℝ} (hv : v ∈ Icc 0 u) : b-v ∈ Icc (b-u) b :=
  ⟨sub_le_sub_left hv.2 b,sub_le_self _ hv.1⟩

theorem upper_add : x ∈ upper z d b (b+u) ↔ ∃ v ∈ Icc 0 u, x ∈ cap z d (b+v) := by
  constructor
  · rintro ⟨v,hv,hx⟩
    exact ⟨v-b,⟨sub_nonneg.mpr hv.1,by linarith only [hv.2]⟩,by rwa [show b+(v-b) = v by ring]⟩
  rintro ⟨v,hv,hx⟩
  exact ⟨b+v,add_mem hv,hx⟩

theorem upper_sub : x ∈ upper z d (b-u) b ↔ ∃ v ∈ Icc 0 u, x ∈ cap z d (b-v) := by
  constructor
  · rintro ⟨v,hv,hx⟩
    exact ⟨b-v,⟨sub_nonneg.mpr hv.2,by linarith only [hv.1]⟩,by rwa [sub_sub_cancel]⟩
  rintro ⟨v,hv,hx⟩
  exact ⟨b-v,sub_mem hv,hx⟩

theorem Scene.interval (e : Scene θ d u h) (hc : 50000 ≤ C) (b : ℝ) :
    Sweep C h (fun r => upper (θ,r) d b (b+u))
      (fun r => upper (θ,r) d (b-u) b) (convexChart θ d b u) :=
  e.group hc (T := Icc 0 u)
    ⟨left_mem_Icc.mpr e.angle.1.le,right_mem_Icc.mpr e.angle.1.le,Subset.rfl⟩
    (upper_sheet e.base e.turn ..) (upper_sheet e.base e.turn ..)
    (fun _ _ _ => upper_add) (fun _ _ _ => upper_sub)

theorem Scene.endpoints (e : Scene θ d u h) (hc : 50000 ≤ C) (b : ℝ) :
    Sweep C h (fun r => join (θ,r) d b (b+u))
      (fun r => join (θ,r) d (b-u) b) (convexChart θ d b u) := by
  have hw : Steps u {0,u} := by
    refine ⟨by simp,by simp,?_⟩
    intro v hv
    simp only [mem_insert_iff,mem_singleton_iff] at hv
    rcases hv with rfl|rfl
    · exact left_mem_Icc.mpr e.angle.1.le
    exact right_mem_Icc.mpr e.angle.1.le
  refine e.group hc hw (pair e.base e.turn ..) (pair e.base e.turn ..) ?_ ?_
  · intro r _ x
    simp [join]
  intro r _ x
  simp [join,or_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan
end
