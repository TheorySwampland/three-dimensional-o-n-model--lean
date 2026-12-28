module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Ball
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Ball.Place
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import ONModel3D.StatisticalMechanics.Stiffness.Twist.Shell

/-!
# Magnetic cells in any common frame

The closed unit neighborhood of each integer site contains the
usual unit cell, even when its origin is at a corner. An arbitrary
common similarity leaves the exterior covariance coefficient unchanged.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior.Ball

open Critical NonGaussian Stress Scaling MeasureTheory QFTInfra.Foundation
open Metric (closedBall mem_closedBall)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {μ : FieldLaw 2} {p : RealTest} {Δ k : ℝ} {r s : ℕ}
    {Q : Matrix (Fin 3) (Fin 3) ℝ} {I J : Set Site}

def origin (i : Site) : Point 2 := location ⟨1,one_pos⟩ i

def cells (I : Set Site) : Set (Point 2) :=
  ⋃ i ∈ I, closedBall (origin i) 1

def region (Q : Matrix (Fin 3) (Fin 3) ℝ) (b : Point 2) (k : ℝ) (I : Set Site) :=
  place Q b k '' cells I

theorem norm_origin (i : Site) : ‖origin i‖ = ‖i‖ :=
  (norm_sample_site ⟨1,one_pos⟩ i).trans (one_mul _)

theorem cells_inner (hi : I ⊆ (box r : Set Site)) :
    cells I ⊆ core (1+(r:ℝ)) := by
  intro x hx
  obtain ⟨i,hi',hh⟩ := Set.mem_iUnion₂.mp hx
  have hd := mem_closedBall.mp hh
  rw [dist_eq_norm] at hd
  exact (norm_le_norm_sub_add x (origin i)).trans
    (add_le_add hd ((norm_origin i).trans_le (mem_box_norm.mp (hi hi'))))

theorem cells_outer (hj : J ⊆ (box s : Set Site)ᶜ) :
    cells J ⊆ outside s := by
  intro x hx
  obtain ⟨i,hj',hh⟩ := Set.mem_iUnion₂.mp hx
  have hd := mem_closedBall.mp hh
  rw [dist_eq_norm,norm_sub_rev] at hd
  have hi : i ∉ box s := hj hj'
  rw [mem_box_norm,not_le] at hi
  obtain ⟨n,hn⟩ := StatisticalMechanics.Stiffness.Twist.norm_eq_natCast i
  have hl : s + 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_lt.mp (hi.trans_eq hn))
  have hl' : (s:ℝ) + 1 ≤ ‖origin i‖ := by
    rw [norm_origin,hn]
    exact_mod_cast hl
  change (s:ℝ) ≤ ‖x‖
  linarith only [hd,hl',norm_sub_norm_le (origin i) x]

theorem reports (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : μ ∈ clusterLaws ν S p) (hc : ConformalLaw μ Δ)
    (hQ : Q.transpose * Q = 1) (b : Point 2) (hk : 0 < k)
    (hs : 0 < s) (hi : I ⊆ (box r : Set Site)) (hj : J ⊆ (box s : Set Site)ᶜ) :
    Separated μ (region Q b k I) (region Q b k J)
      (4200 * Real.sqrt ((1 + (r:ℝ)) / s)) := by
  have hb := cluster hν hS h hc (show 0 < 1 + (r:ℝ) by positivity) (Nat.cast_pos.mpr hs)
  exact (hb.mono (cells_inner hi) (cells_outer hj) le_rfl).place_image hc hQ b hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior.Ball
end
