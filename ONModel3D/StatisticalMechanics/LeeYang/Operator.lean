module

public import ONModel3D.StatisticalMechanics.LeeYang.Admits

/-! Sources written as vectors at each site, and a wave interaction whose
transverse part is an arbitrary finite family of such sources. The only
condition is the norm bound at every site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Filter MeasureTheory
open scoped InnerProductSpace Topology

variable {I : Type*} {N : ℕ+} {a : Fin N} {H : (I → Spin N) → ℝ}

/-- Coordinates of one vector at each site, without the auxiliary coordinate. -/
def vectors (c : I → SpinSpace N) : Axis I N → ℝ
  | none => 0
  | some (i,j) => c i j

@[simp] theorem vectors_none (c : I → SpinSpace N) : vectors c none = 0 := rfl

@[simp] theorem vectors_some (c : I → SpinSpace N) (i : I) (j : Fin N) :
    vectors c (some (i,j)) = c i j := rfl

/-- Square of a vector without its component along the distinguished axis. -/
theorem sum_erase_sq {z : SpinSpace N} (hz : z a = 0) :
    ∑ j ∈ Finset.univ.erase a, (z j)^2 = ‖z‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_erase_add _ _ (Finset.mem_univ a), hz]
  simp

variable [Fintype I]

theorem signal_vectors {c : I → SpinSpace N} (hc : ∀ i, c i a = 0) (σ : I → Spin N) :
    signal a (vectors c) σ = ((∑ i, ⟪c i, (σ i).val⟫_ℝ : ℝ) : ℂ) := by
  rw [signal, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [source_apply, PiLp.inner_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = a
  · subst hj
    simp [hc]
  · simp [phase, hj, mul_comm]

theorem signal_axis (s : I → ℝ) (σ : I → Spin N) :
    signal a (beam s a) σ = -Complex.I * ((∑ i, s i * (σ i).val a : ℝ) : ℂ) := by
  rw [signal_projection]
  simp [phase, projection]

variable {E : Type*} [Fintype E] {s : I → ℝ} {c : E → I → SpinSpace N}

/-- The square of an axial source plus the squares of transverse sources. -/
def square (a : Fin N) (s : I → ℝ) (c : E → I → SpinSpace N) (σ : I → Spin N) : ℝ :=
  (∑ i, s i * (σ i).val a)^2 + ∑ l, (∑ i, ⟪c l i, (σ i).val⟫_ℝ)^2

theorem gain_square (hc : ∀ l i, c l i a = 0) (σ : I → Spin N) :
    gain a (beam s a) (fun l => vectors (c l)) σ = (square a s c σ : ℂ) := by
  simp only [gain, signal_vectors (hc _), signal_axis, square, mul_pow, neg_sq, Complex.I_sq]
  push_cast
  ring

omit [Fintype I] in
theorem directions_vectors (hc : ∀ l i, c l i a = 0)
    (hs : ∀ i (w : E → ℝ), ∑ l, (w l)^2 ≤ 1 → ‖∑ l, w l • c l i‖ ≤ s i) :
    directions (beam s a) (fun l => vectors (c l)) ⊆ causal I a := by
  rintro _ ⟨w, hw, rfl⟩
  have hv (i : I) (j : Fin N) :
      (∑ l, w l • vectors (c l)) (some (i,j)) = (∑ l, w l • c l i) j := by
    simp [Finset.sum_apply]
  have h0 (i : I) : (∑ l, w l • c l i) a = 0 := by simp [hc]
  refine ⟨by simp [Finset.sum_apply], fun i => ?_⟩
  have hn := hs i w hw
  have hp : 0 ≤ s i := (norm_nonneg _).trans hn
  have ha : (beam s a + ∑ l, w l • vectors (c l)) (some (i,a)) = s i := by
    rw [Pi.add_apply, hv, h0, beam_some, ite_eq_left rfl, add_zero]
  have hj : ∑ j ∈ Finset.univ.erase a,
      ((beam s a + ∑ l, w l • vectors (c l)) (some (i,j)))^2 = ‖∑ l, w l • c l i‖^2 := by
    rw [← sum_erase_sq (h0 i)]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Pi.add_apply, hv, beam_some, ite_eq_right (Finset.mem_erase.mp hj).1, zero_add]
  rw [ha, hj]
  exact ⟨hp, pow_le_pow_left₀ (norm_nonneg _) hn 2⟩

theorem continuous_square : Continuous (square a s c) := by
  have hσ (i : I) : Continuous fun σ : I → Spin N => (σ i).val :=
    continuous_subtypeVal.comp (continuous_apply i)
  exact ((continuous_finsetSum _ fun i _ => continuous_const.mul
    ((EuclideanSpace.proj a).continuous.comp (hσ i))).pow 2).add
      (continuous_finsetSum _ fun l _ => (continuous_finsetSum _ fun i _ =>
        continuous_const.inner (𝕜 := ℝ) (hσ i)).pow 2)

theorem Admits.square [Nonempty I] (h : Admits a H) (hc : ∀ l i, c l i a = 0)
    (hs : ∀ i (w : E → ℝ), ∑ l, (w l)^2 ≤ 1 → ‖∑ l, w l • c l i‖ ≤ s i) :
    Admits a (fun σ => H σ + LeeYang.square a s c σ) := by
  obtain ⟨hh, x, P, M, r, hx, hp, hm⟩ := h
  have hv (l : E) : vectors (c l) none = 0 := rfl
  have hl := hm.evolve hx (beam_none s a) hv zero_le_one (tendsto_level I)
  have he (σ : I → Spin N) : Complex.exp (((1 : ℝ) : ℂ) *
      gain a (beam s a) (fun l => vectors (c l)) σ) * (Real.exp (H σ + r) : ℂ) =
        (Real.exp (H σ + LeeYang.square a s c σ + r) : ℂ) := by
    rw [gain_square hc, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
      ← Real.exp_add, one_mul, add_right_comm, add_comm (H σ + r)]
  simp_rw [he] at hl
  exact ⟨hh.add continuous_square, x, _, _, r, hx,
    hp.evolve hv (directions_vectors hc hs) zero_le_one, hl⟩

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
