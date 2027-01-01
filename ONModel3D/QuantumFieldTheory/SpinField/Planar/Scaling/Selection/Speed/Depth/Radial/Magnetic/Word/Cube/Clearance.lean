module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Insert

/-! Allow a different free cube for each physical representative.
A gap measured in both radii gives a far test on either side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cube

open MeasureTheory NonGaussian Finset
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.WallGate.Door
open StatisticalMechanics (shift)
open scoped Topology Classical

variable {I : Type} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {s : I → ℕ} {x : I → Site} {F G : I → Observable} {H : Observable}
    {A C : ℝ} {i j : I}

structure Clear (s : I → ℕ) (x : I → Site) : Prop where
  pos : ∀ i, 1 ≤ s i
  gap : Pairwise (fun i j => 8*((s i:ℝ)+s j) ≤ ‖x i - x j‖)

theorem Clear.far (h : Clear s x) (hij : i ≠ j) (hv : Near (s j) (x j) H) :
    Far (s i) (x i) H := by
  obtain ⟨hc,B,hb,ht⟩ := hv
  refine ⟨hc,B,hb,fun u hu => ?_⟩
  have hp := norm_sub_le_norm_sub_add_norm_sub (x j) u (x i)
  rw [norm_sub_rev (x j) u] at hp
  linarith only [h.gap hij.symm,ht u hu,hp,Nat.cast_nonneg (α := ℝ) (s j)]

theorem Clear.apart (h : Clear s x) (hij : i ≠ j) {u v : Site}
    (hu : u ∈ localRim (s i) (x i)) (hv : v ∈ localRim (s j) (x j)) :
    (s i:ℝ) ≤ ‖u-v‖ := by
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (x i) u (x j)
  have h₂ := norm_sub_le_norm_sub_add_norm_sub u v (x j)
  rw [norm_sub_rev (x i) u] at h₁
  linarith only [h.gap hij,h₁,h₂,localRim_le hu,localRim_le hv,
    Nat.cast_nonneg (α := ℝ) (s i),Nat.cast_nonneg (α := ℝ) (s j)]

theorem Clear.disjoint (h : Clear s x) :
    Pairwise (fun i j => Disjoint (localRim (s i) (x i)) (localRim (s j) (x j))) := by
  intro i j hij
  refine disjoint_left.mpr fun u hu hv => ?_
  have he := h.apart hij hu hv
  rw [sub_self,norm_zero] at he
  exact (Nat.cast_pos.mpr (h.pos i)).not_ge he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cube
end
