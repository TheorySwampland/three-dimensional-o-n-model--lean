module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Inner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Outer

/-! Dilation and translation on the magnetic multiplet. A priori both
actions allow arbitrary real matrices in the color labels. The three-point
function fixes every matrix entry by taking one external magnetic point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology

namespace WardFlux

open Critical.Interaction hiding radius
open QFTInfra.CFT
local notation "axisSlot" => StressTensor.IsingIII.WardCharge.direction

variable {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}
  {P D : Matrix (Fin 2) (Fin 2) ℝ}

namespace Pole

open StressTensor.Charge (e e_ne)

theorem magnetic (hK : UnitTwoPoint K Δ) (p q : Fin 2) :
    K 2 (colors p q) centers = if p = q then 1 else 0 := by
  have he := hK p q 0 e e_ne.symm
  rw [Geometry.interaction_radius, zero_sub, Geometry.radius_neg, unit_radius,
    Real.one_rpow] at he
  exact he

theorem magnetic_scaled (hK : UnitTwoPoint K Δ) (p q : Fin 2) {s : ℝ} (hs : 0 < s) :
    K 2 (colors p q) (s • centers) = if p = q then s ^ (-2 * Δ) else 0 := by
  have he : s • centers = ![0, s • e] := by
    funext i
    fin_cases i <;> simp [centers]
  have h := hK p q 0 _ (smul_ne_zero hs.ne' e_ne).symm
  rw [Geometry.interaction_radius, zero_sub, Geometry.radius_neg,
    Geometry.radius_smul hs.le, unit_radius, mul_one] at h
  rw [he]
  exact h

theorem radial_derivative (hK : UnitTwoPoint K Δ) (hs : MagneticSmooth K)
    (p q : Fin 2) :
    fderiv ℝ (K 2 (colors p q)) centers (axisSlot 1 0) = if p = q then -2 * Δ else 0 := by
  let F := K 2 (colors p q)
  let γ : ℝ → Config 2 2 := fun s => s • centers
  have hγ : HasDerivAt γ centers 1 := by
    simpa only [one_smul] using (hasDerivAt_id' (1:ℝ)).smul_const centers
  have h₁ : γ 1 = centers := one_smul ℝ _
  have hF : HasFDerivAt F (fderiv ℝ F centers) (γ 1) := by
    rw [h₁]
    exact ((hs _ _ _ injective).differentiableAt (by simp)).hasFDerivAt
  have he : (F ∘ γ) =ᶠ[𝓝 1] fun s => if p = q then s ^ (-2 * Δ) else 0 := by
    filter_upwards [lt_mem_nhds zero_lt_one] with s hs
    exact magnetic_scaled hK p q hs
  have hd : HasDerivAt (fun s : ℝ => if p = q then s ^ (-2 * Δ) else 0)
      (if p = q then -2 * Δ else 0) 1 := by
    split
    · simpa using Real.hasDerivAt_rpow_const (p := -2 * Δ) (.inl (one_ne_zero : (1:ℝ) ≠ 0))
    exact hasDerivAt_const _ _
  have ha : axisSlot (1 : Fin 2) 0 = centers := by
    funext i b
    fin_cases i <;> fin_cases b <;> norm_num [centers, e,
      StressTensor.IsingIII.WardCharge.direction, Pi.single_apply]
  rw [ha]
  exact (hF.comp_hasDerivAt 1 hγ).unique (hd.congr_of_eventuallyEq he)

theorem colors_zero (p q r : Fin 2) : Function.update (colors p q) 0 r = colors r q := by
  funext i
  fin_cases i <;> simp [colors]

theorem colors_one (p q r : Fin 2) : Function.update (colors p q) 1 r = colors p r := by
  funext i
  fin_cases i <;> simp [colors]

end Pole

/-- The two low modes preserve the magnetic multiplet, with no choice of
normalization or diagonal color basis imposed on the matrices. -/
def ActsOnMultiplet (G : ScalarStressKernel 2 (Fin 2)) (K : Kernel 2)
    (P D : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ n (l : Fin n → Fin 2) (y : Config 2 n), Function.Injective y →
    ∃ j, Apart j y ∧ ∀ i : Fin n,
      (∀ b : Fin 3, translation G l i b j y =
        ∑ r, P (l i) r * fderiv ℝ (K n (Function.update l i r)) y (axisSlot i b)) ∧
      dilation G l i j y = ∑ r, D (l i) r * K n (Function.update l i r) y

theorem ActsOnMultiplet.dilation_matrix (ha : ActsOnMultiplet G K P D)
    (hg : G.IsConformal (fun _ => Δ)) (ht : HasStressThreePoint G Δ)
    (hk : UnitTwoPoint K Δ) : D = Δ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext p q
  obtain ⟨j, hj, h⟩ := ha 2 (Pole.colors p q) Pole.centers Pole.injective
  have he := (h 0).2.symm.trans (Pole.dilation_pole hg ht hj p q)
  have hm (r : Fin 2) : K 2 (Function.update (Pole.colors p q) 0 r) Pole.centers =
      if r = q then 1 else 0 := by
    erw [Pole.colors_zero]
    exact Pole.magnetic hk r q
  simp only [hm, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at he
  simpa [Pole.colors, Matrix.one_apply, mul_ite] using he

theorem ActsOnMultiplet.translation_matrix (ha : ActsOnMultiplet G K P D)
    (hg : G.IsConformal (fun _ => Δ)) (ht : HasStressThreePoint G Δ)
    (hk : UnitTwoPoint K Δ) (hs : MagneticSmooth K) (hΔ : 0 < Δ) : P = 1 := by
  have hD := ha.dilation_matrix hg ht hk
  ext q p
  obtain ⟨j, hj, h⟩ := ha 2 (Pole.colors p q) Pole.centers Pole.injective
  have he := Pole.global_dilation hg ht hj p q
  rw [Pole.dilation_pole hg ht hj p q, (h 1).2, (h 1).1 0] at he
  change (if p = q then Δ else 0) + (∑ r, D q r *
    K 2 (Function.update (Pole.colors p q) 1 r) Pole.centers) +
    (∑ r, P q r * fderiv ℝ (K 2 (Function.update (Pole.colors p q) 1 r))
      Pole.centers (axisSlot 1 0)) = 0 at he
  have hm (r : Fin 2) : K 2 (Function.update (Pole.colors p q) 1 r) Pole.centers =
      if p = r then 1 else 0 := by
    erw [Pole.colors_one]
    exact Pole.magnetic hk p r
  have hd (r : Fin 2) : fderiv ℝ (K 2 (Function.update (Pole.colors p q) 1 r))
      Pole.centers (axisSlot 1 0) = if p = r then -2 * Δ else 0 := by
    erw [Pole.colors_one]
    exact Pole.radial_derivative hk hs p r
  simp only [hm, hd,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at he
  rw [hD, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at he
  rw [Matrix.one_apply]
  apply mul_left_cancel₀ hΔ.ne'
  by_cases hq : q = p
  · rw [ite_eq_left hq.symm, ite_eq_left hq] at he
    rw [ite_eq_left hq]
    linarith only [he]
  rw [ite_eq_right (Ne.symm hq), ite_eq_right hq] at he
  rw [ite_eq_right hq]
  linarith only [he]

/-- The antisymmetric first moment only needs pointwise decay. -/
def RotationLimit (G : ScalarStressKernel 2 (Fin 2)) : Prop :=
  ∀ n (l : Fin n → Fin 2) (y : Config 2 n), Function.Injective y →
    ∀ (i : Fin n) (a b : Fin 3), Tendsto (fun k => rotation G l i a b k y) atTop (𝓝 0)

theorem RotationLimit.zero (hr : RotationLimit G) (hg : G.IsConformal (fun _ => Δ))
    {n j : ℕ} (l : Fin n → Fin 2) {y : Config 2 n} (hj : Apart j y)
    (i : Fin n) (a b : Fin 3) : rotation G l i a b j y = 0 :=
  tendsto_nhds_unique (tendsto_const_nhds.congr' ((eventually_ge_atTop j).mono
    fun _ h => rotation_eq hg hj h l i a b)) (hr n l y hj.injective i a b)

theorem ActsOnMultiplet.calibration (ha : ActsOnMultiplet G K P D)
    (hg : G.IsConformal (fun _ => Δ)) (ht : HasStressThreePoint G Δ)
    (hk : UnitTwoPoint K Δ) (hs : MagneticSmooth K) (hΔ : 0 < Δ)
    (hr : RotationLimit G) : Calibration G K Δ := by
  have hP := ha.translation_matrix hg ht hk hs hΔ
  have hD := ha.dilation_matrix hg ht hk
  intro m l y hy
  obtain ⟨j, hj, h⟩ := ha m l y hy
  refine ⟨j, hj, fun i => ⟨fun b => ?_, ?_, hr.zero hg l hj i⟩⟩
  · rw [(h i).1 b, hP]
    simp [Matrix.one_apply, ite_mul]
  rw [(h i).2, hD]
  simp [Matrix.one_apply, mul_ite, ite_mul]

end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
