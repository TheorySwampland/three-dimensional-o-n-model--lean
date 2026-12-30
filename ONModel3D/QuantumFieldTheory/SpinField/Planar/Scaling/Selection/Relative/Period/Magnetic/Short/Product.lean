module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Decay

/-! Products of bounded coefficient sequences remain bounded.
A common spectral cutoff for all coordinates follows by testing
the finitely many coordinate linear forms of one basis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short

open Module Filter Finset
open Letter.Period.Magnetic.Germ (WeakBound)

variable {R : Type} [CommRing R] [Algebra ℝ R] {x y : ℕ → R}

theorem weak_power (ρ : R →ₐ[ℝ] ℝ) {M : ℕ} (hM : (RingHom.ker ρ.toRingHom)^M = ⊥)
    {t : R} (ht : 0 < ρ t) (hu : ρ t < 1) : WeakBound (fun n : ℕ => t^n) := by
  let d := (ρ t)⁻¹ • t - 1
  have hd : d ∈ RingHom.ker ρ.toRingHom := by
    change ρ d = 0
    rw [show d = (ρ t)⁻¹ • t - 1 from rfl,map_sub,map_smul,map_one,smul_eq_mul,
      inv_mul_cancel₀ ht.ne',sub_self]
  refine perturbed hM (D := fun _ _ : Unit => d) (fun _ _ => hd) ht.le hu
    (x := fun n _ => t^n) (fun n _ => ?_) ()
  rw [Fintype.sum_unique,show d = (ρ t)⁻¹ • t - 1 from rfl,sub_mul,one_mul,add_sub_cancel,
    smul_mul_assoc,smul_inv_smul₀ ht.ne',pow_succ']

theorem weak_add (hx : WeakBound x) (hy : WeakBound y) :
    WeakBound (fun n => x n+y n) := by
  intro L
  obtain ⟨C,hC⟩ := hx L
  obtain ⟨D,hD⟩ := hy L
  refine ⟨C+D,fun n => ?_⟩
  rw [map_add]
  exact (abs_add_le _ _).trans (add_le_add (hC _) (hD _))

variable [FiniteDimensional ℝ R]

theorem weak_product (hx : WeakBound x) (hy : WeakBound y) :
    WeakBound (fun n => x n*y n) := by
  let b := finBasis ℝ R
  have he (n : ℕ) : x n * y n = ∑ i, b.coord i (x n) • (b i * y n) := by
    conv_lhs => rw [← b.sum_repr (x n),sum_mul]
    exact sum_congr rfl fun i _ => smul_mul_assoc _ _ _
  simp only [he]
  refine weak_sum (s := univ) fun i _ L => ?_
  obtain ⟨C,hC⟩ := hx (b.coord i)
  obtain ⟨D,hD⟩ := hy (L.comp (LinearMap.mulLeft ℝ (b i)))
  refine ⟨C*D,fun n => ?_⟩
  rw [map_smul,smul_eq_mul,abs_mul]
  exact mul_le_mul (hC n) (hD n) (abs_nonneg _) ((abs_nonneg _).trans (hC n))

theorem weak_all {I : Type} {V : I → Type} {l : Filter I} {f : ∀ i, V i → ℕ → R}
    (h : ∀ μ : Dual ℝ R, ∀ᶠ i in l, ∀ v : V i, ∃ C, ∀ᶠ n in atTop, |μ (f i v n)| ≤ C) :
    ∀ᶠ i in l, ∀ v, WeakBound (f i v) := by
  let b := finBasis ℝ R
  filter_upwards [eventually_all.mpr (fun j => h (b.coord j))] with i hi v
  refine weak_eventually fun L => ?_
  choose C hC using fun j => hi j v
  refine ⟨∑ j, C j * |L (b j)|,?_⟩
  filter_upwards [eventually_all.mpr hC] with n hn
  rw [← b.sum_repr (f i v n),map_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [map_smul,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (hn j) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short
end
