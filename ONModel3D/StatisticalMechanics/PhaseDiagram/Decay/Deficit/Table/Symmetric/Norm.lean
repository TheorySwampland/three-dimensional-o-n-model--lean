module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Symmetric.Derivative
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Factorial

/-! The square norm of the derivative tables of `exp (-(A : z ^ r) / r!)` for
`r ≤ 3`, non-gaussianity/slow/stitch.md (9). The cost of the degree `d` is
`d ^ (d / 3)`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Symmetric

open Finset

open Tensor Partition

theorem square_relabel {ι κ V : Type} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ]
    [Fintype V] (e : κ ≃ ι) (F : (κ → V) → ℝ) :
    square (fun x : ι → V => F fun q => x (e q)) = square F := by
  unfold square
  congr 1
  exact (Equiv.arrowCongr e.symm (Equiv.refl V)).sum_comp fun x => F x ^ 2

theorem square_smul {ι V : Type} [DecidableEq ι] [Fintype ι] [Fintype V] {c : ℝ} (hc : 0 ≤ c)
    (F : (ι → V) → ℝ) : square (fun x => c * F x) = c * square F := by
  unfold square
  simp_rw [mul_pow]
  rw [← mul_sum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem square_sign {ι V : Type} [DecidableEq ι] [Fintype ι] [Fintype V] (l : ℕ)
    (F : (ι → V) → ℝ) : square (fun x => (-1) ^ l * F x) = square F := by
  unfold square
  simp_rw [mul_pow, ← pow_mul, mul_comm l 2, pow_mul, neg_one_sq, one_pow, one_mul]

/-- The square norm of the derivative table in terms of the tensor power. -/
theorem square_removal {ι V : Type} [DecidableEq ι] [Fintype ι] [Fintype V] {r l : ℕ} (hr : 0 < r)
    (hι : Fintype.card ι = l * r) {A : (Fin r → V) → ℝ} (hs : IsSymmetric A) :
    square (fun x : ι → V => removal (layerAt r A x) univ) =
      (l.uniformBell r : ℝ) * square (symmetrize (power (I := Fin l) A)) := by
  let e : Fin l × Fin r ≃ ι := Fintype.equivOfCardEq (by simp [hι])
  have h (x : ι → V) : removal (layerAt r A x) univ = (l.uniformBell r : ℝ) *
      ((-1) ^ l * symmetrize (power (I := Fin l) A) fun q => x (e q)) := by
    have := removal_layer hr hs e.toEmbedding x
    rwa [map_univ_equiv] at this
  simp_rw [h]
  rw [square_smul (Nat.cast_nonneg _), square_sign, square_relabel e]

/-- The number of partitions against the root of the factorial. -/
theorem uniformBell_div_le {r l : ℕ} (hr : 1 ≤ r) (hr3 : r ≤ 3) (hl : 1 ≤ l) :
    (l.uniformBell r : ℝ) / (l.factorial : ℝ) ^ (((r:ℝ) - 1) / 2) ≤
      81 ^ l * ((l * r : ℕ) : ℝ) ^ (((l * r : ℕ) : ℝ) / 3) := by
  have f0 : (0:ℝ) < l.factorial := by exact_mod_cast l.factorial_pos
  have r1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have r3 : (r:ℝ) ≤ 3 := by exact_mod_cast hr3
  have l1 : (1:ℝ) ≤ l := by exact_mod_cast hl
  have l0 : (0:ℝ) < l := by linarith
  have b1 : (1:ℝ) ≤ ((l * r : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  set b : ℝ := ((l * r : ℕ) : ℝ) with hb
  have b0 : 0 < b := by linarith
  have be : b = l * r := by rw [hb]; push_cast; ring
  have count : (l.uniformBell r : ℝ) * l.factorial ≤ b ^ b := by
    have h := Nat.uniformBell_mul_eq l (n := r) (by omega)
    have h1 : l.uniformBell r * l.factorial ≤ (l * r) ^ (l * r) := by
      refine le_trans ?_ (Nat.factorial_le_pow _)
      rw [← h]
      refine Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by positivity))
    rw [hb, Real.rpow_natCast]; exact_mod_cast h1
  have low : (l:ℝ) ^ (l:ℝ) ≤ 3 ^ (l:ℝ) * (l.factorial : ℝ) := by
    simpa [Real.rpow_natCast] using pow_le_factorial l
  set p : ℝ := ((r:ℝ) + 1) / 2 with hp
  have p0 : 0 ≤ p := by positivity
  have root : ((l:ℝ) ^ (l:ℝ)) ^ p ≤ (3 ^ (l:ℝ)) ^ p * (l.factorial : ℝ) ^ p := by
    rw [← Real.mul_rpow (by positivity) f0.le]
    exact Real.rpow_le_rpow (by positivity) low p0
  have step : b ^ b ≤ 81 ^ l * b ^ (b / 3) * (l.factorial : ℝ) ^ p := by
    have s1 : b ^ b = b ^ (l * ((r:ℝ) - 1) / 2) * ((l:ℝ) ^ (l:ℝ)) ^ p * ((r:ℝ) ^ (l:ℝ)) ^ p := by
      rw [mul_assoc, ← Real.mul_rpow (by positivity) (by positivity),
        ← Real.mul_rpow l0.le (by linarith), ← be, ← Real.rpow_mul b0.le, ← Real.rpow_add b0]
      congr 1; rw [be, hp]; ring
    have s2 : b ^ (l * ((r:ℝ) - 1) / 2) ≤ b ^ (b / 3) :=
      Real.rpow_le_rpow_of_exponent_le b1 (by rw [be]; nlinarith)
    have s3 : (3 ^ (l:ℝ)) ^ p * ((r:ℝ) ^ (l:ℝ)) ^ p ≤ 81 ^ l := by
      rw [← Real.mul_rpow (by positivity) (by positivity), ← Real.mul_rpow (by norm_num) (by linarith),
        ← Real.rpow_mul (by linarith), mul_comm (l:ℝ), Real.rpow_mul (by linarith), Real.rpow_natCast]
      refine pow_le_pow_left₀ (by positivity) ?_ l
      calc (3 * (r:ℝ)) ^ p ≤ (3 * r) ^ (2:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by rw [hp]; linarith)
        _ = (3 * r) ^ 2 := by norm_cast
        _ ≤ 81 := by nlinarith
    calc b ^ b = b ^ (l * ((r:ℝ) - 1) / 2) * ((l:ℝ) ^ (l:ℝ)) ^ p * ((r:ℝ) ^ (l:ℝ)) ^ p := s1
      _ ≤ b ^ (b / 3) * ((3 ^ (l:ℝ)) ^ p * (l.factorial : ℝ) ^ p) * ((r:ℝ) ^ (l:ℝ)) ^ p := by gcongr
      _ = ((3 ^ (l:ℝ)) ^ p * ((r:ℝ) ^ (l:ℝ)) ^ p) * b ^ (b / 3) * (l.factorial : ℝ) ^ p := by ring
      _ ≤ _ := by gcongr
  have split : (l.factorial : ℝ) ^ p = (l.factorial : ℝ) ^ (((r:ℝ) - 1) / 2) * l.factorial := by
    nth_rw 3 [← Real.rpow_one (l.factorial : ℝ)]
    rw [← Real.rpow_add f0]; congr 1; rw [hp]; ring
  rw [div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ f0
  calc _ ≤ b ^ b := count
    _ ≤ _ := step
    _ = _ := by rw [split]; ring

/-- non-gaussianity/slow/stitch.md (9). -/
theorem derivative_square_le : ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 1 ≤ r → r ≤ 3 →
    ∀ (ι V : Type) [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] (l : ℕ), 1 ≤ l →
      Fintype.card ι = l * r → ∀ A : (Fin r → V) → ℝ, IsSymmetric A → ∀ M : ℝ, square A ≤ M →
        ∀ a, (2 ≤ r → OpBound a A (M * (l:ℝ) ^ (-100 : ℝ))) →
          square (fun x : ι → V => removal (layerAt r A x) univ) ≤
            C ^ l * M ^ l * ((l * r : ℕ) : ℝ) ^ (((l * r : ℕ) : ℝ) / 3) := by
  refine ⟨162, by norm_num, fun r hr hr3 ι V _ _ _ _ l hl hι A hs M hA a op => ?_⟩
  have hM : 0 ≤ M := (square_nonneg A).trans hA
  rw [square_removal (by omega) hι hs]
  have h1 := symmetric_power_le hr hr3 hl hs hA a op
  have h2 := uniformBell_div_le hr hr3 hl
  calc _ ≤ (l.uniformBell r : ℝ) * (2 ^ l * M ^ l / (l.factorial : ℝ) ^ (((r:ℝ) - 1) / 2)) := by gcongr
    _ = 2 ^ l * M ^ l * ((l.uniformBell r : ℝ) / (l.factorial : ℝ) ^ (((r:ℝ) - 1) / 2)) := by ring
    _ ≤ 2 ^ l * M ^ l * (81 ^ l * ((l * r : ℕ) : ℝ) ^ (((l * r : ℕ) : ℝ) / 3)) := by gcongr
    _ = _ := by rw [show (162:ℝ) = 2 * 81 by norm_num, mul_pow]; ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Symmetric
end
