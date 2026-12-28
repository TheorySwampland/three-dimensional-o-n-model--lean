module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period

/-!
# Decay of the true angular two-bond function at all separations
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period

open Filter MeasureTheory
open scoped Topology


open StatisticalMechanics
open Critical NonGaussian Construction Construction.WallGate
open NonGaussian.Threshold (betaChi_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem current_cap (i : Fin 3) (x : Site) (σ : SpinConfiguration 2) :
    |Current.bond betaChi i x σ| ≤ betaChi := by
  have he := Flow.bond_im σ (x,i)
  change Current.bond betaChi i x σ = _ at he
  rw [he, abs_mul, abs_of_pos betaChi_pos, abs_neg]
  exact mul_le_of_le_one_right betaChi_pos.le ((Complex.abs_im_le_norm _).trans_eq (Circle.norm_coe _))

theorem separated_currents (hν : IsFreeBoundaryState betaChi ν) {s : ℕ} {C : ℝ}
    (hs : 0 < s) (hC : 0 < C)
    (hc : Cost betaChi (box (4*s)) (box s) (cubeWall (4*s)) C)
    (x y : Site) (hd : 16*(s:ℝ) < dist x y) (i j : Fin 3) :
    |∫ σ, Current.bond betaChi i x σ * Current.bond betaChi j y σ ∂ν.toMeasure| ≤
      C^2 * (prediction (Flow.atom i) s * prediction (Flow.atom j) s) := by
  have ha : Apart ![x,y] s := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [dist_comm y x]
  let k : Fin 2 → Fin 3 := ![i,j]
  have hh := (wall_bound hν hC hs hc ha).estimate (X := fun a => Flow.atom (k a)) hν hs ha
    (fun _ => (Flow.atom_local _).bounded) (fun _ => ((Flow.atom_local _).mono hs).depends)
  have he (z : Site) (a : Fin 3) (σ : SpinConfiguration 2) :
      Flow.atom a (QFTInfra.Lattice.MaximalCorrelation.translate z σ) = Current.bond betaChi a z σ :=
    congrFun (Flow.atom_shift a z) σ
  simpa only [boxWord, Fin.prod_univ_two, k, Matrix.cons_val_zero, Matrix.cons_val_one, he] using! hh

theorem pair_decay (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ K : ℝ, 0 < K ∧ ∀ (x y : Site) (i j : Fin 3),
      |∫ σ, Current.bond betaChi i x σ * Current.bond betaChi j y σ ∂ν.toMeasure| ≤
        K / (1 + dist x y)^4 := by
  obtain ⟨C,hC,hc⟩ := cost_inner ht
  obtain ⟨B,hB,hb⟩ := (boundedMirror hν ht).predictions hν ht
  obtain ⟨K,hK,hscale⟩ := Near.scale (betaChi^2) (C^2*B^2)
    (pow_pos betaChi_pos 2) (by positivity)
  refine ⟨K,hK,?_⟩
  intro x y i j
  obtain ⟨R,hR⟩ := exists_nat_gt (dist x y)
  have hh : dist x y ≤ 16*(R:ℝ) := by linarith only [hR, Nat.cast_nonneg (α := ℝ) R]
  have hm : |∫ σ, Current.bond betaChi i x σ * Current.bond betaChi j y σ ∂ν.toMeasure| ≤
      betaChi^2 := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := betaChi^2) ?_).trans_eq ?_
    · exact .of_forall fun σ => by
        rw [Real.norm_eq_abs, abs_mul, sq]
        exact mul_le_mul (current_cap _ _ _) (current_cap _ _ _) (abs_nonneg _) betaChi_pos.le
    rw [probReal_univ, mul_one]
  have ht' := hscale R 1 _ _ le_rfl dist_nonneg hh hm
  simp only [one_pow, mul_one] at ht'
  apply ht'
  intro s hs _ hd
  have hp : 0 < s := by omega
  refine (separated_currents hν hp hC (hc s hs) x y hd i j).trans ?_
  have hu (l : Fin 3) : 0 ≤ (s:ℝ)^2 * prediction (Flow.atom l) s :=
    mul_nonneg (sq_nonneg _) (prediction_nonneg _ _)
  have h := mul_le_mul_of_nonneg_left
    (mul_le_mul (hb s s le_rfl i) (hb s s le_rfl j) (hu j) hB.le) (sq_nonneg C)
  rw [le_div_iff₀ (by positivity)]
  convert h using 1 <;> ring

theorem signed_decay (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ K : ℝ, 0 < K ∧ ∀ (i j : Fin 3) (r : ℕ),
      |Current.signedPair ν betaChi i j r| ≤ K / (1 + (r:ℝ))^4 := by
  obtain ⟨K,hK,hh⟩ := pair_decay hν ht
  refine ⟨K,hK,?_⟩
  intro i j r
  have he := hh 0 (Pi.single i (r:ℤ)) j j
  rw [dist_zero_left, Pi.norm_single, Int.norm_eq_abs, Int.cast_natCast,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] at he
  unfold Current.signedPair
  split
  · rw [abs_neg]; exact he
  · exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period
end
