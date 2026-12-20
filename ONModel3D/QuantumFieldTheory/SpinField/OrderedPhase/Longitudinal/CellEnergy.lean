module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.CubeEnergy
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.CostDecay

/-! Summing the block energy estimate in longitudinal-zero/block.md,
lines 17–22. The inverse cell equivalence identifies each block with a
translated cube. Each positive coordinate edge is charged at its initial site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

def cellVector (n : ℕ) (F : Site → ℝ) : EuclideanSpace ℝ (Cell n) :=
  WithLp.toLp 2 (fun i => F (site n i))

theorem cellVector_apply (n : ℕ) (F : Site → ℝ) (i : Cell n) :
    cellVector n F i = F (site n i) := rfl

theorem cell_energy_le {j n : ℕ} (h : j ≤ n) (F : Site → ℝ) :
    ‖(1 - cellProjection n j) (cellVector n F)‖^2 ≤
      3 * ((2 : ℝ)^(n-j))^2 * ∑ d : Fin 3, ∑ i : Cell n,
        ‖F (site n i + Pi.single d 1) - F (site n i)‖^2 := by
  have hs (G : Cell n → ℝ) :
      (∑ i, G i) = ∑ a, ∑ b, G ((cellEquiv h).symm (a,b)) :=
    (Equiv.sum_comp (cellEquiv h).symm G).symm.trans (Fintype.sum_prod_type _)
  let D (d : Fin 3) (i : Cell n) := ‖F (site n i + Pi.single d 1) - F (site n i)‖^2
  have hb (a : Cell j) :
      (∑ b : Cell (n-j), ‖((1 - cellProjection n j) (cellVector n F))
        ((cellEquiv h).symm (a,b))‖^2) ≤
        3 * ((2 : ℝ)^(n-j))^2 * ∑ d, ∑ b, D d ((cellEquiv h).symm (a,b)) := by
    simp only [LinearMap.sub_apply, one_apply_eq_self, PiLp.sub_apply, cellProjection,
      blockProjection_equiv_apply (cellEquiv h) (cellEquiv_fst h), cellVector_apply, D,
      site_cellEquiv_symm]
    simpa only [smul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] using!
      cube_energy_le (2^(n-j)) (Nat.pow_pos (by decide : 0 < 2)) ((2^(n-j) : ℕ) • site j a) F
  rw [EuclideanSpace.norm_sq_eq, hs]
  refine (Finset.sum_le_sum (fun a _ => hb a)).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  exact congrArg (fun t : ℝ => 3 * ((2 : ℝ)^(n-j))^2 * t)
    (Finset.sum_congr rfl fun d _ => (hs (D d)).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
