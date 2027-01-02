module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Model
import Mathlib.Tactic.Linarith

/-! Use the actual exterior image of the empty state for the vacuum constraint. This separates the vacuum eigenvector and fixes the row independently of either choice of protection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Critical
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Eliminate (low)
open Letter.Packet.Field.Annulus.Symmetry (fixed fixed_closed fixedEigen sector)
open Mobius.Table (Kit diagram)
open Diagram (Graph)

variable {Q : FieldLaw 2} {Δ P : ℝ} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r : ℕ}

namespace Grade

variable (s : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ P))
    (u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal P))
    (b : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3))
    {F : Frame κ} {N : Tuning κ} {k : Kit κ}
    {f : (κ → ℝ) →L[ℝ] space Q Δ} {g : space Q Δ →L[ℝ] κ → ℝ} {D : (κ → ℝ) →L[ℝ] κ → ℝ}
local notation "K" => normalizedKernel Q

omit [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem vacuum_separates {B : ℝ} {z : (Fin 1 → ℝ) →L[ℝ] space Q Δ}
    (hc : Channel ((1:ℝ) • radial K Δ B) f g D z (1/2))
    (he : ∀ c, z (Pi.single c 1) = Mobius.Table.state K Δ 1) (x : Fin 1 → ℝ)
    (h : ∀ _ : Fin 1, ∑ j, g (Mobius.Table.state K Δ 1) j * g (z x) j = 0) : x = 0 := by
  have hx : g (z x) = x 0 • g (Mobius.Table.state K Δ 1) := by
    rw [← he 0,← map_smul,← map_smul]
    refine congrArg (fun t => g (z t)) (funext fun i => ?_)
    rw [Subsingleton.elim i 0]
    simp
  have hs : ∑ j, g (z x) j * g (z x) j = 0 := by
    refine Eq.trans ?_ ((congrArg (x 0 * ·) (h 0)).trans (mul_zero _))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc]
    exact congrArg (· * g (z x) j) (congrFun hx j)
  refine hc.read_injective (show g (z x) = g (z 0) from ?_)
  rw [map_zero,map_zero]
  exact funext fun j => mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg _)).mp hs j (Finset.mem_univ _))

theorem calibrate_vacuum (h : Realization F N K Δ k f g D)
    (hu : Diagram.Weight.Bound F.cost (fun ω : Graph F.protect F.ratio.val =>
      diagram K Δ k F.ratio.val ω.2.val)) (hn : N.finer ≠ 0)
    (c : Control (radial K Δ F.ratio.val) f g D (F.ratio.val^3))
    (a : Slice (fixed s.system s.orthogonal) (radial K Δ F.ratio.val) f g
      (Grade.Fixed.fold s e u) (Grade.Fixed.spread s e u)) :
    ∃ x : Grade.Model s e u b F N k f g D,
      x.vacuum = g (Mobius.Table.state K Δ 1) := by
  have hB : 1 < F.ratio.val := by linarith only [h.fit.protect,h.fit.ratio_ge]
  obtain ⟨p,n,hp,hep,hip⟩ := s.point_channel hB c (F.pointFactor_pos N Δ)
  obtain ⟨v,_,hv,hev,_⟩ := s.vacuum_channel hB c
  let w := g (Mobius.Table.state K Δ 1)
  have hiv := vacuum_separates hv hev
  let M := {N with normal := n, vacuum := w}
  have hM : Realization F M K Δ k f g D :=
    ⟨h.geometry,h.linear,h.small,h.fit,h.soft,
      ⟨h.paid.bridge,h.paid.vacuum,h.paid.point,h.paid.probe,h.paid.outer,h.paid.long,
        h.paid.fine,h.paid.apart,h.paid.soft⟩,h.prints⟩
  let _ : CompleteSpace (fixed s.system s.orthogonal) :=
    (fixed_closed s.system s.orthogonal).completeSpace_coe
  have hc := Grade.Fixed.channel s e u b hB a c
  obtain ⟨J,hJ⟩ := hc.detector
  have ho := baseline_steady F.period_gt hM.sound F.cost_pos hu s.value_one
  obtain ⟨z,d,hf,hs,hc',_⟩ := hM.solvable c.inverse c.unit ho s.small hn
    hp hep hip hv hev hiv (a.coefficient c) hc hJ
  exact ⟨⟨n,w,hM,c,hu,z,d,hf,hs,hc'⟩,rfl⟩

end Grade

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
