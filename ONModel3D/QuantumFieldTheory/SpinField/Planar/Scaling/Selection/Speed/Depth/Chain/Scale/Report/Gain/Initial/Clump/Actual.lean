module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Clump.Network
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Clump.Sensor
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Clump.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Convert separation on the letter lattice to separation of the true
free boxes before bounding the simultaneous bad readings. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Clump

open MeasureTheory Finset Reference StatisticalMechanics
open Critical NonGaussian Stress
open Stress.Fixed.Construction.Mesh.Root
open Recovery.Layer.Band Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart Meet.Restart
open UniqueCFT.Report (Law)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
local notation "free" => Recovery.Block.Compact.Cut.law

private theorem tile_region {l b : ℕ} {i z : Site} (hi : i ∈ StatisticalMechanics.move z (box b)) :
    Block.tile 0 l i ⊆ StatisticalMechanics.move (Block.center 0 l z) (box (Tree.combine b l)) := by
  intro x hx
  apply in_cube.mpr
  calc
    _ ≤ dist x (Block.center 0 l i) + dist (Block.center 0 l i) (Block.center 0 l z) :=
      dist_triangle _ _ _
    _ ≤ (l : ℝ) + (Block.width l : ℝ) * (b : ℝ) := by
      rw [Block.center_dist, ← dist_eq_norm]
      exact add_le_add (Block.tile_dist hx)
        (mul_le_mul_of_nonneg_left (in_cube.mp hi) (Nat.cast_nonneg _))
    _ = _ := by unfold Tree.combine; push_cast; ring

private theorem disjoint_of_far {x y : Site} {b : ℕ} (h : 2 * (b : ℝ) < dist x y) :
    Disjoint (StatisticalMechanics.move x (box b)) (StatisticalMechanics.move y (box b)) := by
  apply Finset.disjoint_left.mpr
  intro z hz hw
  linarith only [in_cube.mp hz, in_cube.mp hw, dist_triangle_left x y z, h]

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

theorem crowded_box {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {l b : ℕ} (P : Recovery.Letter.Sensor A 0 l)
      (I : Finset Site) (E : ∀ i, Set (↥(StatisticalMechanics.move i (box b)) → A)) (s p : ℝ) (K : ℕ),
      0 ≤ p → 1 ≤ Tree.combine b l →
      8 * (Tree.combine b l : ℝ) < (Block.width l : ℝ) * s →
      (∀ i ∈ I, (∫ σ, localMass (reading P) (StatisticalMechanics.move i (box b)) (E i) σ
        ∂(free (StatisticalMechanics.move (Block.center 0 l i) (box (4 * Tree.combine b l)))).toMeasure) ≤ p) →
      ((reading P).draw ν).toMeasure.real
        (crowded I s K (fun i => cylinder (StatisticalMechanics.move i (box b)) (E i))) ≤
        ((I.card : ℝ) * (C * p)) ^ K := by
  obtain ⟨C, hC, hbound⟩ := crowded_draw (A := A) hν
  refine ⟨C, hC, fun {l b} P I E s p K hp hrad hs hfree => ?_⟩
  have hw : 0 < (Block.width l : ℝ) := Nat.cast_pos.mpr (Block.width_pos _)
  have hr : (Tree.combine b l : ℝ) = (b : ℝ) * (Block.width l : ℝ) + l := by
    simp [Tree.combine]
  have hsmall : 2 * (b : ℝ) < s := by
    apply (mul_lt_mul_iff_right₀ hw).mp
    have he := mul_nonneg (Nat.cast_nonneg (α := ℝ) b) hw.le
    linarith only [hs, hr, he, Nat.cast_nonneg (α := ℝ) l]
  apply hbound (reading P) I (fun i => StatisticalMechanics.move i (box b)) E
    (Block.center 0 l) (fun _ => Tree.combine b l) s p K hp (fun _ _ => hrad) _ _ hfree
  · intro Q _ hQ
    refine ⟨fun _ hx _ hy hxy => disjoint_of_far (hsmall.trans_le (hQ hx hy hxy)), ?_⟩
    intro x hx y hy hxy
    apply disjoint_of_far
    rw [Block.center_dist, ← dist_eq_norm, Nat.cast_mul, Nat.cast_ofNat]
    have hdist := mul_le_mul_of_nonneg_left (hQ hx hy hxy) hw.le
    exact (show 2 * (4 * (Tree.combine b l : ℝ)) < _ by linarith only [hs]).trans_le hdist
  · intro i _
    exact localMass_depends P (StatisticalMechanics.move i (box b)) (E i) (fun _ => tile_region)

theorem crowded_actual {ν : ProbabilityMeasure Ω} {S : LatticeFamily}
    {J : Type} [Fintype J] {q r m : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d₀ : ℝ} (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Tag.Fits ν ε f R e d₀) (hψ : Stair.Interior ψ)
    (freq : ℝ) (g : J → RealTest) (z t : ℝ) (L : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n b K : ℕ) (I : Finset Site)
      (E : ∀ i, Set (↥(StatisticalMechanics.move i (box b)) → A × Tag.Bits)) (s d : ℝ), 0 ≤ d →
      let l := radius m L n
      let P := masked hν hS h hψ (accepted ν g m z t L) freq g m z t L n
      1 ≤ Tree.combine b l →
      8 * (Tree.combine b l : ℝ) < (Block.width l : ℝ) * s →
      (∀ i ∈ I, (∫ σ, localMass (reading P) (StatisticalMechanics.move i (box b)) (E i) σ
        ∂(free (StatisticalMechanics.move (Block.center 0 l i) (box (4 * Tree.combine b l)))).toMeasure) ≤ d ^ (1 / 6 : ℝ)) →
      (letters hν S h ψ freq g m z t L n).toMeasure.real
        (crowded I s K (fun i => cylinder (StatisticalMechanics.move i (box b)) (E i))) ≤
          ((I.card : ℝ) * (C * d ^ (1 / 6 : ℝ))) ^ K := by
  obtain ⟨C, hC, hbound⟩ := crowded_box (A := A × Tag.Bits) hν
  refine ⟨C, hC, fun n b K I E s d hd hrad hsep hfree => ?_⟩
  rw [← actual_draw hν hS h hψ freq g z t L n]
  exact hbound _ I E s _ K (Real.rpow_nonneg hd _) hrad hsep hfree

theorem spatial_volume {I : Finset Site} {o : Site} {R K : ℕ} {C d x : ℝ}
    (hR : 1 ≤ R) (hI : I ⊆ StatisticalMechanics.move o (box (10 * R)))
    (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hx : x ≤ ((I.card : ℝ) * (C * d ^ (1 / 6 : ℝ))) ^ K) :
    x ≤ (21 ^ (3 : ℕ) * C * (R : ℝ) ^ 3 * d ^ (1 / 6 : ℝ)) ^ K := by
  have hsize : (I.card : ℝ) ≤ (21 * (R : ℝ)) ^ 3 := by
    refine (Nat.cast_le.mpr (card_le_card hI)).trans ?_
    rw [StatisticalMechanics.move, card_map, PhaseDiagram.Pressure.box_card]
    push_cast
    have hR' : 1 ≤ (R : ℝ) := by exact_mod_cast hR
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hR']) _
  refine hx.trans (pow_le_pow_left₀ (by positivity) ?_ _)
  calc
    _ ≤ (21 * (R : ℝ)) ^ 3 * (C * d ^ (1 / 6 : ℝ)) :=
      mul_le_mul_of_nonneg_right hsize (mul_nonneg hC (Real.rpow_nonneg hd _))
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Clump
end
