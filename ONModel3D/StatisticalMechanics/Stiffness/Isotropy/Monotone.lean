module

public import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.Tensor

/-! Monotonicity in the tangential momenta. Reflection positivity for a current
parallel to the mirror makes its symbol nondecreasing in the momentum across
the mirror, so the symbol has a limit along the diagonal of a coordinate plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy

open Filter MeasureTheory Set Ward
open scoped Topology
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N} {F : Fin 3 → Fin 3 → Momentum → ℂ} {C : ℝ}

theorem mem_plane {p q : ℝ} : (![p, q] : Fin 2 → ℝ) ∈ interior (cube 2) ↔
    |p| < Real.pi ∧ |q| < Real.pi := by
  rw [interior_cube]
  simp only [Set.mem_pi, mem_univ, true_implies, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, mem_Ioo, abs_lt]

theorem cons_vec (t p q : ℝ) : (Fin.cons t ![p, q] : Momentum) = ![t, p, q] := rfl

theorem mem_punctured_vec {x y z : ℝ} : (![x, y, z] : Momentum) ∈ interior zone \ {0} ↔
    (|x| < Real.pi ∧ |y| < Real.pi ∧ |z| < Real.pi) ∧ (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) := by
  refine and_congr ?_ ?_
  · rw [mem_interior_iff]
    simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
    rfl
  · rw [mem_singleton_iff]
    constructor
    · intro h
      by_contra! hc
      apply h
      rw [hc.1, hc.2.1, hc.2.2]
      funext i
      fin_cases i <;> rfl
    · rintro h he
      rcases h with h | h | h
      exacts [h (congrFun he 0), h (congrFun he 1), h (congrFun he 2)]

theorem continuousAt_line (h : HasTensor β ν T F) (i j : Fin 3) {t p q : ℝ}
    (hk : (![t, p, q] : Momentum) ∈ interior zone \ {0}) :
    ContinuousAt (fun s : ℝ => tensor F ![s, p, q] i j) t := by
  have hc := (Complex.continuous_re.continuousAt).comp (continuousAt_cut (h i j).2.1 hk)
  exact hc.comp (f := fun s : ℝ => (![s, p, q] : Momentum)) (continuous_cons ![p, q]).continuousAt

variable (h : HasTensor β ν T F) (hr : IsReflectionPositiveState ν.toMeasure)
  (hT : T.adjoint = -T) (h₀ : 0 ≤ C) (hC : ∀ i j, ∀ k ∈ zone, k ≠ 0 → ‖F i j k‖ ≤ C)

include h hr hT

theorem tensor_even (t p q : ℝ) (i : Fin 3) :
    tensor F ![-t, p, q] i i = tensor F ![t, p, q] i i := by
  have := tensor_turn h hr hT (Equiv.refl _) ![-1, 1, 1] (by intro i; fin_cases i <;> simp)
    ![-t, p, q] i i
  have hk : turnMap (Equiv.refl _) ![-1, 1, 1] ![-t, p, q] = ![t, p, q] := by
    funext i
    fin_cases i <;> simp [turnMap]
  rw [hk] at this
  rw [Equiv.refl_apply] at this
  rw [this]
  fin_cases i <;> simp

theorem tensor_swap (x y z : ℝ) : tensor F ![x, y, z] 0 0 = tensor F ![y, x, z] 1 1 := by
  have := tensor_turn h hr hT (Equiv.swap 0 1) (fun _ => 1) (fun _ => .inl rfl) ![y, x, z] 0 0
  have hk : turnMap (Equiv.swap 0 1) (fun _ => 1) ![y, x, z] = ![x, y, z] := by
    funext i
    fin_cases i
    · simp [turnMap]
    · simp [turnMap]
    · simp [turnMap, show Equiv.swap (0 : Fin 3) 1 2 = 2 from rfl]
  rw [hk, Equiv.swap_apply_left] at this
  rw [this]
  ring

theorem tensor_exchange (x y z : ℝ) : tensor F ![x, y, z] 0 0 = tensor F ![x, z, y] 0 0 := by
  have := tensor_turn h hr hT (Equiv.swap 1 2) (fun _ => 1) (fun _ => .inl rfl) ![x, y, z] 0 0
  have hk : turnMap (Equiv.swap 1 2) (fun _ => 1) ![x, y, z] = ![x, z, y] := by
    funext i
    fin_cases i
    · simp [turnMap, show Equiv.swap (1 : Fin 3) 2 0 = 0 from rfl]
    · simp [turnMap]
    · simp [turnMap]
  rw [hk, show Equiv.swap (1 : Fin 3) 2 0 = 0 from rfl] at this
  rw [this]
  ring

include h₀ hC

/-- A tangential symbol is nondecreasing across a coordinate mirror. -/
theorem tensor_monotone {s y b : ℝ} (hs : s ≠ 0) (hs' : |s| < Real.pi) (hy : 0 ≤ y) (hyb : y ≤ b)
    (hb : b < Real.pi) : tensor F ![0, y, s] 0 0 ≤ tensor F ![0, b, s] 0 0 := by
  rcases hyb.eq_or_lt with rfl | hyb
  · exact le_rfl
  rw [tensor_swap h hr hT, tensor_swap h hr hT]
  have hP := regular_periodic h hr h₀ hC
  let G (k : Momentum) : ℂ := ((-1 : ℝ) : ℂ) * periodic F 1 1 k
  have hG (k : Momentum) : G k = ((-tensor F k 1 1 : ℝ) : ℂ) := by
    simp only [G, periodic_diagonal h hr hT]
    push_cast
    ring
  have hp : (![0, s] : Fin 2 → ℝ) ∈ interior (cube 2) := mem_plane.mpr ⟨by simp [Real.pi_pos], hs'⟩
  have hm : Measurable G := (hP.measurable 1 1).const_mul _
  have hbG (k : Momentum) : ‖G k‖ ≤ C := by
    rw [norm_mul, Complex.norm_real, norm_neg, norm_one, one_mul]
    exact hP.bound 1 1 k
  have hR : Reads (fun z => -twist β ν T T 1 1 z) G :=
    ((hP.reads 1 1).smul (-1)).congr fun x => (neg_one_mul _).symm
  have hK := level_hankel hR hm hbG
    (fun k => by rw [hG, Complex.ofReal_re])
    (fun k hk => continuousAt_const.mul (hP.continuousAt 1 1 k hk)) (tangent_positive hr) hp
    (fun he => hs (congrFun he 1))
  have hc {t : ℝ} (ht : |t| < Real.pi) :
      ContinuousAt (fun t => (G (Fin.cons t ![0, s])).re) t := by
    simp only [hG, Complex.ofReal_re]
    exact (continuousAt_line h 1 1 (mem_punctured_vec.mpr
      ⟨⟨ht, by simp [Real.pi_pos], hs'⟩, .inr (.inr hs)⟩)).neg
  have ha {t : ℝ} (ht : 0 ≤ t) (ht' : t < Real.pi) : |t| < Real.pi ∧ |-t| < Real.pi := by
    rw [abs_neg, abs_of_nonneg ht]
    exact ⟨ht', ht'⟩
  have hbb := ha (hy.trans hyb.le) hb
  have hyy := ha hy (hyb.trans hb)
  have hS := (cosSlope_three (integrable_slice hm hbG _) hK ⟨hy.trans hyb.le, hb⟩
    ⟨hc hbb.1, hc hbb.2⟩).1 y ⟨hy, hyb⟩ (hc hyy.1) (hc hyy.2)
  have hd : 0 < Real.cos y - Real.cos b := sub_pos.mpr
    (Real.strictAntiOn_cos ⟨hy, (hyb.trans hb).le⟩ ⟨hy.trans hyb.le, hb.le⟩ hyb)
  have hn := mul_nonneg hS hd.le
  rw [cosSlope, div_mul_cancel₀ _ hd.ne'] at hn
  simp only [hG, Complex.ofReal_re, cons_vec, tensor_even h hr hT] at hn
  linarith

/-- The symbol converges along the diagonal of a coordinate plane. -/
theorem exists_level : ∃ ρ : ℝ, Tendsto (fun t : ℝ => tensor F ![0, t, t] 0 0) (𝓝[>] 0) (𝓝 ρ) := by
  have hm : MonotoneOn (fun t : ℝ => tensor F ![0, t, t] 0 0) (Ioo 0 Real.pi) := by
    intro s hs t ht hst
    have hs' : |s| < Real.pi := by rw [abs_of_pos hs.1]; exact hs.2
    have ht' : |t| < Real.pi := by rw [abs_of_pos ht.1]; exact ht.2
    refine (tensor_monotone h hr hT h₀ hC hs.1.ne' hs' hs.1.le hst ht.2).trans ?_
    dsimp only
    rw [tensor_exchange h hr hT]
    exact tensor_monotone h hr hT h₀ hC ht.1.ne' ht' hs.1.le hst ht.2
  have hb : BddBelow ((fun t : ℝ => tensor F ![0, t, t] 0 0) '' Ioo 0 Real.pi) := by
    refine ⟨-C, ?_⟩
    rintro _ ⟨t, _, rfl⟩
    exact neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans (norm_cut_le (hC 0 0) h₀ _))
  exact ⟨_, hm.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.mpr Real.pi_pos) hb⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy
end
