module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Spin
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Tactic.Linarith

/-! A single strict support bound for the tagged tests leaves room
for a wall at a fixed fraction of the coarse width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain

open Critical MeasureTheory Filter
open Equator.Window.Prediction (gap gap_cast)
open Recovery.Letter Recovery.Letter.Restart Recovery.Layer.Match
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)

theorem margin {ν : ProbabilityMeasure (SpinConfiguration 2)} {ε d : ℝ} {q r : ℕ}
    {A : Type} [Fintype A] [MeasurableSpace A] {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain} {ψ : RealTest}
    (h : Tag.Fits ν ε f R e d) (hψ : ∀ x, 1/4 ≤ ‖x‖ → ψ x = 0) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ {J : Type} [Fintype J] (g : J → RealTest),
      (∀ j x, 3/8 < ‖x‖ → g j x = 0) → ∀ᶠ m : ℕ in atTop, ∀ a i,
        Mask.coefficient m (Tag.menu ψ f) g a i ≠ 0 →
          gap 0 i + (width m/N+1)/100 ≤ m := by
  have hs : IsClosed (⋃ j, tsupport ⇑(f j)) :=
    isClosed_iUnion_of_finite fun j => isClosed_tsupport _
  obtain ⟨u,hu,hs⟩ := exists_lt_subset_ball hs (Set.iUnion_subset h.strict)
  let b := max (3/8 : ℝ) u
  have hb : b < 1/2 := max_lt (by norm_num) hu
  have hδ : 0 < (1:ℝ)/2 - b := sub_pos.mpr hb
  obtain ⟨k,hk⟩ := exists_nat_gt (1/((1:ℝ)/2-b))
  let N := max 2 k
  have hN : 2 ≤ N := le_max_left _ _
  have hNpos : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hNinv : 1/(N:ℝ) ≤ 1/2-b := by
    have hkN : (k:ℝ) ≤ N := Nat.cast_le.mpr (le_max_right _ _)
    have h' := (div_lt_iff₀ hδ).mp (hk.trans_le hkN)
    exact (div_le_iff₀ hNpos).mpr (by simpa only [mul_comm] using h'.le)
  refine ⟨N,hN,?_⟩
  intro J _ g hg
  have hzero (a : Tag.Slot (Piece.Row q r) J) (x : Piece.Position) (hx : b < ‖x‖) :
      Stair.bundle (Tag.menu ψ f) g a x = 0 := by
    rcases a with ⟨(_|j),c⟩ | ⟨j,c⟩
    · exact hψ x ((show (1:ℝ)/4 ≤ 3/8 by norm_num).trans ((le_max_left _ _).trans hx.le))
    · change f j x = 0
      by_contra he
      have hv := hs (Set.mem_iUnion.mpr ⟨j,subset_tsupport _ he⟩)
      rw [Metric.mem_ball,dist_zero_right] at hv
      exact (not_lt.mpr (le_max_right _ _)) (hx.trans hv)
    · exact hg j x ((le_max_left _ _).trans_lt hx)
  refine Eventually.of_forall fun m a i ha => ?_
  have hn : ‖Stair.point m i‖ ≤ b := by
    by_contra! hn
    apply ha
    simp [Mask.coefficient,Mask.weight,Stair.coefficient,Stair.stencil,hzero a _ hn]
  have hw : 0 < (width m:ℝ) := Nat.cast_pos.mpr (width_pos _)
  have hi : (gap 0 i:ℝ) ≤ b*(width m:ℝ) := by
    rwa [Stair.norm_point,div_le_iff₀ hw,← dist_zero_right,← gap_cast] at hn
  have hround (v : ℕ) : (v+1)/100 ≤ v := by omega
  have hq : (((width m/N+1)/100:ℕ):ℝ) ≤ ((1:ℝ)/2-b)*(width m:ℝ) := by
    calc
      _ ≤ ((width m/N:ℕ):ℝ) := Nat.cast_le.mpr (hround _)
      _ ≤ (width m:ℝ)/(N:ℝ) := by
        apply (le_div_iff₀ hNpos).mpr
        exact_mod_cast Nat.div_mul_le_self (width m) N
      _ = (1/(N:ℝ))*(width m:ℝ) := by rw [one_div,div_eq_mul_inv,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right hNinv hw.le
  have he : ((2*(gap 0 i + (width m/N+1)/100):ℕ):ℝ) ≤ (width m:ℝ) := by
    push_cast
    linarith only [hi,hq]
  have he' : 2*(gap 0 i + (width m/N+1)/100) ≤ 2*m+1 := Nat.cast_le.mp he
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain
end
