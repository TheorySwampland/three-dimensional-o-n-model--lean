module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Pole.Impulse

/-! The defect of the implicit column has summable scalar coordinates. The sum of each coordinate against an impulse with no constant component cannot create a nonzero limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole

open Network.Flow (Channel)
open Filter Finset
open scoped Topology Ring InnerProductSpace


open Matrix Module
open scoped Classical

theorem Uniform.summable {f : ℕ → ℕ → ℝ} {x : ℕ → ℝ} (h : Uniform f)
    (hx : ∀ n, HasSum (f n) (x n)) : Summable x := by
  obtain ⟨C,_,hC⟩ := h
  have h₁ := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have h₂ := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  refine Summable.of_norm_bounded ((h₂.mul_left C).mul_right (∑' k : ℕ, (1/2:ℝ)^k)) fun n => ?_
  rw [← (hx n).tsum_eq]
  have ht := h₁.mul_left (C*(1/4:ℝ)^n)
  have hm (k) : ‖f n k‖ ≤ C * (1/4:ℝ)^n * (1/2:ℝ)^k := by
    rw [Real.norm_eq_abs]
    exact hC n k
  rw [← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm (hx n).summable.norm).trans
    ((hx n).summable.norm.tsum_le_tsum hm ht)

theorem Modes.limit_zero {p : ℕ} {x : ℕ → ℝ} {a : ℝ}
    (h : Modes p {1}ᶜ x) (ht : Tendsto x atTop (𝓝 a)) : a = 0 := by
  have hg : Modes p {1} x := by
    apply Modes.lift (c := 1) rfl
    apply Modes.small
    unfold difference
    simpa only [Function.comp_apply,one_mul,sub_self] using!
      (ht.comp (tendsto_add_atTop_nat p)).sub ht
  exact tendsto_nhds_unique ht (h.disjoint hg disjoint_compl_left)

variable {ι τ J : Type} [CommRing J] [Algebra ℝ J] [Fintype ι] [Fintype τ]
    [DecidableEq τ] [FiniteDimensional ℝ J] {K : ℕ → Matrix ι ι J}
    {U : Matrix ι τ J} {A T : Matrix τ τ J} {P : Matrix τ ι J}
    {ρ : J →ₐ[ℝ] ℝ} {p : ℕ}

theorem Regular.summable (h : Regular ρ p P K U A T)
    (v : τ → J) (i : ι) (μ : Dual ℝ J) :
    Summable (fun n => μ ((forward T U v - history K (forward T U v)) n i)) := by
  obtain ⟨m,hm⟩ := h.nil
  have ht := h.decay.tail (x := fun k => U *ᵥ A^(k+1) *ᵥ v)
    (grows_mat (x := fun k => A^(k+1) *ᵥ v) (grows_power hm h.initial v) U) μ i
  simp only [Pi.sub_apply,map_sub]
  exact ht.summable (h.equation.tail h.inverse v i μ)

omit [FiniteDimensional ℝ J] in
theorem Regular.constant (h : Regular ρ p P K U A T) (v : τ → J) (n : ℕ) :
    ρ ∘ (P *ᵥ forward T U v n) = ρ ∘ v := by
  have he := congrArg ρ.toRingHom.mapMatrix h.inverse
  have ha : ρ.toRingHom.mapMatrix A = 1 := h.initial
  rw [map_mul,ha,one_mul,map_one] at he
  rw [forward,Matrix.mulVec_mulVec,h.projected,Matrix.one_mulVec]
  funext i
  change ρ.toRingHom ((T^n *ᵥ v) i) = ρ (v i)
  rw [ρ.toRingHom.map_mulVec]
  have ht : (T^n).map ρ.toRingHom = 1 := by
    change ρ.toRingHom.mapMatrix (T^n) = _
    rw [map_pow,he,one_pow]
  rw [ht,one_mulVec]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole
end
