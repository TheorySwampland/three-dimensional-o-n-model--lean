module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Tail.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Tail.Patch

/-! # Uniform exponential moments at both ends of each color -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail

open Construction StatisticalMechanics Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)
open scoped Topology
open Classical

open WallGate WallGate.Angle

variable {t u s L n r R : ℕ} {Ω : Finset Site} {x y : Site} {i : Fin 2}

variable {σ C K T : ℝ} {d : ℕ}

theorem Stage.Good.end_moment {m : Stage} {A D : Finset Site}
    (g : m.Good A Ω) (hT : 1 ≤ T)
    (hσ : 0 < σ) (hC : 0 ≤ C) (hp : Thin.PowerOne σ C K)
    (hd : 1 ≤ d) (hk : K ≤ d) (hprice : C * ((1:ℝ) / d) ^ σ ≤ 1 / (4 * T))
    (hr : d ≤ R) (hb : D ⊆ box (64 * R)) (hf : ∀ x ∈ D, ∀ y ∈ m.F, (R:ℝ) ≤ ‖y-x‖)
    (N : BondState A → ℕ) (hc : ∀ ω, N ω ≤ (m.arms m.V D ω).card) :
    (∑ ω, T ^ N ω * Band.weight (Report.freeLaw Ω) ω) ≤ patchCost d := by
  have h := (g.moment hT hσ hC hp hd hk hprice hr hb hf) _ _ g.valid
  rw [Band.total, mul_one] at h
  exact le_trans (Finset.sum_le_sum fun ω _ =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hT (hc ω)) (Band.weight_nonneg _ _)) h

theorem end_moment (hT : 1 ≤ T) (hσ : 0 < σ) (hC : 0 ≤ C)
    (hp : Thin.PowerOne σ C K) (hd : 1 ≤ d) (hk : K ≤ d)
    (hprice : C * ((1:ℝ) / d) ^ σ ≤ 1 / (4 * T))
    (hs : 2 * (u+1) ≤ s) (hr : 2 * d ≤ s) (hl : 16 * s ≤ L)
    (ha : annulus u L ⊆ Ω) (i : Fin 2) (b : Bool) :
    (∑ ω : BondState (annulus u L), T ^ (Band.ends s L (Band.record s L ω) i b).card *
      Band.weight (Report.freeLaw Ω) ω) ≤ Stage.patchCost d := by
  cases b
  · refine (near_good (by omega : 1 ≤ s) hl ha i).end_moment hT hσ hC hp hd hk hprice
      (by omega : d ≤ s / 2) ?_ ?_ _ (fun ω => near_active hs hl ω i)
    · exact fun _ hx => box_le_box (by omega : s ≤ 64 * (s / 2)) (Finset.mem_sdiff.mp hx).1
    · intro x hx y hy
      rcases Finset.mem_union.mp hy with h | h
      · exact wall_gap hx h (.inr (by omega))
      · exact wall_gap hx h (.inl (by omega))
  · refine (far_good hs hl ha i).end_moment hT hσ hC hp hd hk hprice
      (by omega : d ≤ L / 16) ?_ ?_ _ (fun ω => far_active hs hl ω i)
    · exact fun _ hx => box_le_box (by omega : 3 * L / 4 ≤ 64 * (L / 16))
        (Finset.mem_sdiff.mp hx).1
    · intro x hx y hy
      rcases Finset.mem_union.mp hy with h | h
      · exact wall_gap hx h (.inr (by omega))
      · exact wall_gap hx h (.inl (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail
end
