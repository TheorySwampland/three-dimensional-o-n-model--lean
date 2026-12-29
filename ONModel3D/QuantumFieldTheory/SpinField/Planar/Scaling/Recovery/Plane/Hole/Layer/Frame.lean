module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Layer.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Sector

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Layer

open Filter Finset
open Scaling.Equator.Loop.Time
open Scaling.Equator.Loop.Time.Light

variable {V : Ultrafilter Index} {t : ℕ → ℝ} {ι : Type}
    (Y Z : ι → Region)

theorem mem_patch_iff (S : Finset ι) {i n : ℕ} {x : UniqueCFT.Entropy.Sweep.Site} :
    x ∈ patch (holes Y S) (holes Z S) i n ↔ ∃ j ∈ S, x ∈ patch (Y j) (Z j) i n := by
  simp only [patch,holes,mem_union,mem_biUnion]
  constructor
  · rintro (⟨j,hj,hx⟩ | ⟨j,hj,hx⟩)
    · exact ⟨j,hj,Or.inl hx⟩
    · exact ⟨j,hj,Or.inr hx⟩
  · rintro ⟨j,hj,hx | hx⟩
    · exact Or.inl ⟨j,hj,hx⟩
    · exact Or.inr ⟨j,hj,hx⟩

theorem framed (h : ∀ j, Light.Plane.Framed V t (patch (Y j) (Z j))) (S : Finset ι) :
    Light.Plane.Framed V t (patch (holes Y S) (holes Z S)) := by
  unfold Light.Plane.Framed at h ⊢
  choose C hc hb using h
  refine ⟨1 + ∑ j ∈ S, C j, add_pos_of_pos_of_nonneg zero_lt_one
    (sum_nonneg (fun j _ => (hc j).le)),?_⟩
  filter_upwards [S.eventually_all.mpr (fun j _ => hb j)] with p hp
  intro x hx k
  obtain ⟨j,hj,hx'⟩ := (mem_patch_iff Y Z S).mp hx
  refine (hp j hj x hx' k).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  exact le_trans (single_le_sum (f := C) (fun j _ => (hc j).le) hj)
    (le_add_of_nonneg_left zero_le_one)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Layer
end
