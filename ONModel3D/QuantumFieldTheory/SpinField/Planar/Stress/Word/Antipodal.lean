module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Antipodal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Mesh

/-!
# Recovering the coefficient of an arbitrary probe from separated limits

The two and three insertion words at mesh 1/R have the same magnetic
prefactor. The Ward-normalized three-point function fixes the sign of the
ratio. This argument uses only separated correlations along one mesh.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction NonGaussian Scaling Filter MeasureTheory
open QFTInfra.Foundation QFTInfra.CFT
open scoped Topology

/-- Geometric factor in the antipodal measurement. -/
def probePrefactor (Δ : ℝ) (c : Part) : ℝ :=
  let v := rayPoint c
  let u := (QFTInfra.Foundation.radius v)⁻¹ • v
  Real.pi * QFTInfra.Foundation.radius v ^ 3 / (3 * Δ * contraction (polarization c) (Matrix.vecMulVec u u))

/-- The sign comes from the negative external multiplier. The magnetic
factor cancels at each mesh, including a possible zero spin expectation. -/
theorem antipodal_div_factor_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (D : Calibration) (R : ℕ+) (k : ℕ) (c : Part) (X : Observable) :
    let b := inverseWidth R
    let x := R.val • ray c
    antipodal ν Δ c X R.val / D.factor c R.val =
      -(probePrefactor Δ c) * (word ν Δ B z D b k ![.probe c X, .spin 0, .spin 0] ![0, x, -x] /
        word ν Δ B z D b k ![.spin 0, .spin 0] ![x, -x]) := by
  dsimp only
  have hz : (z (inverseWidth R)).val ^ 2 ≠ 0 := pow_ne_zero _ (z (inverseWidth R)).property.ne'
  rw [word_probe_pair, word_spin_pair, mul_div_mul_left _ _ hz, multiplier,
    resolution_inverseWidth]
  have rearrange (p r f u v : ℝ) :
      p * r ^ 3 * u / v / f = -p * ((-r ^ 3 / f * u) / v) := by
    simp only [div_eq_mul_inv]
    ring
  simp only [inverseWidth, inv_inv]
  exact rearrange (probePrefactor Δ c) (R.val : ℝ) (D.factor c R.val) _ _

theorem rayPoint_pair_injective (c : Part) :
    Function.Injective ![rayPoint c, -rayPoint c] := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact (rayPoint_distinct c hij).elim
  · exact (rayPoint_distinct c hij.symm).elim
  · rfl

theorem rayPoint_triple_injective (c : Part) :
    Function.Injective ![0, rayPoint c, -rayPoint c] := by
  change Function.Injective (Fin.cons (0 : Point 2) ![rayPoint c, -rayPoint c])
  refine Fin.cons_injective_iff.mpr ⟨?_, rayPoint_pair_injective c⟩
  rintro ⟨i, hi⟩
  fin_cases i
  · exact rayPoint_ne_zero c hi
  · exact neg_ne_zero.mpr (rayPoint_ne_zero c) hi

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B : ℝ} {z : Spacing → Spacing}
    {D : Calibration} {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2}

theorem tendsto_word_spin_ray (h : Separated ν Δ B z D (correlations G) integerMesh)
    (c : Part) :
    Tendsto (fun k =>
      let x := (k + 1) • ray c
      word ν Δ B z D (integerMesh k) k ![.spin 0, .spin 0] ![x, -x]) atTop
        (𝓝 (G 2 ![.inl 0, .inl 0] ![rayPoint c, -rayPoint c])) := by
  have hs : ∀ i, Allowed D integerMesh (![Slot.spin 0, .spin 0] i) := by
    intro i
    fin_cases i <;> trivial
  have hx (k : ℕ) : position (integerMesh k) ∘ ![(k + 1) • ray c, -((k + 1) • ray c)] =
      ![rayPoint c, -rayPoint c] := by
    funext i
    fin_cases i
    · exact position_inverseWidth k.succPNat (ray c)
    · exact (position_neg_site _ _).trans (congrArg Neg.neg (position_inverseWidth k.succPNat (ray c)))
  have ht := tendsto_word_fixed h hs (fun k => ![(k + 1) • ray c, -((k + 1) • ray c)])
    _ (rayPoint_pair_injective c) hx
  have hl : continuumLabel ∘ (label ∘ ![Slot.spin 0, .spin 0]) =
      ![Sum.inl 0, Sum.inl 0] := by
    funext i
    fin_cases i <;> rfl
  have hc : (∏ i, coefficient D (![Slot.spin 0, .spin 0] i)) = 1 := by
    rw [Fin.prod_univ_two]
    exact one_mul (1 : ℝ)
  rw [hc, one_mul, correlations, hl] at ht
  exact ht

theorem tendsto_word_probe_ray (h : Separated ν Δ B z D (correlations G) integerMesh)
    {c : Part} {X : Observable} (hX : Admissible c X) :
    Tendsto (fun k =>
      let x := (k + 1) • ray c
      word ν Δ B z D (integerMesh k) k ![.probe c X, .spin 0, .spin 0] ![0, x, -x]) atTop
        (𝓝 (D.coefficient c X *
          G 3 ![.inr (polarization c), .inl 0, .inl 0] ![0, rayPoint c, -rayPoint c])) := by
  have hs : ∀ i, Allowed D integerMesh (![Slot.probe c X, .spin 0, .spin 0] i) := by
    intro i
    fin_cases i
    · exact hX
    · trivial
    · trivial
  have hx (k : ℕ) : position (integerMesh k) ∘ ![0, (k + 1) • ray c, -((k + 1) • ray c)] =
      ![0, rayPoint c, -rayPoint c] := by
    funext i
    fin_cases i
    · change position (integerMesh k) 0 = 0
      funext j
      simp [position]
    · exact position_inverseWidth k.succPNat (ray c)
    · exact (position_neg_site _ _).trans (congrArg Neg.neg (position_inverseWidth k.succPNat (ray c)))
  have ht := tendsto_word_fixed h hs (fun k => ![0, (k + 1) • ray c, -((k + 1) • ray c)])
    _ (rayPoint_triple_injective c) hx
  have hl : continuumLabel ∘ (label ∘ ![Slot.probe c X, .spin 0, .spin 0]) =
      ![Sum.inr (polarization c), Sum.inl 0, Sum.inl 0] := by
    funext i
    fin_cases i <;> rfl
  have hc : (∏ i, coefficient D (![Slot.probe c X, .spin 0, .spin 0] i)) =
      D.coefficient c X := by
    rw [Fin.prod_univ_three]
    change D.coefficient c X * 1 * 1 = _
    rw [mul_one, mul_one]
  rw [hc, correlations, hl] at ht
  exact ht

/-- One three-point limit with a fixed physical direction is enough to identify
its ratio. The magnetic pair may come from another stress calibration. -/
theorem tendsto_antipodal_div_factor_of_ray {D₀ : Calibration}
    (h : Separated ν Δ B z D₀ (correlations G) integerMesh)
    (hm : ∀ (j : Fin 2 → Fin 2) (x : Config 2 2), Function.Injective x →
      G 2 (.inl ∘ j) x = K 2 j x) (hG : HasStressThreePoint G Δ)
    (hK : UnitTwoPoint K Δ) (hd : 0 < Δ) {c : Part} {X : Observable} {t : ℝ}
    (hr : Tendsto (fun k =>
      let x := (k + 1) • ray c
      word ν Δ B z D (integerMesh k) k ![.probe c X, .spin 0, .spin 0] ![0, x, -x]) atTop
        (𝓝 (t * G 3 ![.inr (polarization c), .inl 0, .inl 0] ![0, rayPoint c, -rayPoint c]))) :
    Tendsto (fun n => antipodal ν Δ c X n / D.factor c n) atTop (𝓝 t) := by
  have hs : Tendsto (fun k =>
      let x := (k + 1) • ray c
      word ν Δ B z D (integerMesh k) k ![.spin 0, .spin 0] ![x, -x]) atTop
        (𝓝 (G 2 ![.inl 0, .inl 0] ![rayPoint c, -rayPoint c])) := by
    simpa only [word_spin_pair] using tendsto_word_spin_ray h c
  have hl : (Sum.inl ∘ ![(0 : Fin 2), 0]) = (![Sum.inl 0, Sum.inl 0] : Fin 2 → Fin 2 ⊕ Tensor) := by
    funext i
    fin_cases i <;> rfl
  rw [← hl, hm _ _ (rayPoint_pair_injective c)] at hs
  have hp := unitTwoPoint_antipodal_pos (rayPoint_ne_zero c) hK 0
  have ht := (hr.div hs hp.ne').const_mul (-(probePrefactor Δ c))
  have hnorm : probePrefactor Δ c *
      (G 3 ![.inr (polarization c), .inl 0, .inl 0] ![0, rayPoint c, -rayPoint c] /
        K 2 ![0, 0] ![rayPoint c, -rayPoint c]) = -1 :=
    antipodal_normalization hG hK hd c 0
  erw [mul_div_assoc, neg_mul, mul_left_comm (probePrefactor Δ c), hnorm,
    mul_neg_one, neg_neg] at ht
  apply (tendsto_add_atTop_iff_nat 1).mp
  exact ht.congr fun k => (antipodal_div_factor_eq ν Δ B z D k.succPNat k c X).symm

/-- The coefficient of every allowed probe is determined by the antipodal ratio.
No asymptotic expansion of the annulus prediction enters this limit. -/
theorem tendsto_antipodal_div_factor
    (h : Separated ν Δ B z D (correlations G) integerMesh)
    (hm : ∀ (l : Fin 2 → Fin 2) (x : Config 2 2), Function.Injective x →
      G 2 (.inl ∘ l) x = K 2 l x) (hG : HasStressThreePoint G Δ)
    (hK : UnitTwoPoint K Δ) (hd : 0 < Δ) {c : Part} {X : Observable} (hX : Admissible c X) :
    Tendsto (fun n => antipodal ν Δ c X n / D.factor c n) atTop
      (𝓝 (D.coefficient c X)) :=
  tendsto_antipodal_div_factor_of_ray h hm hG hK hd (tendsto_word_probe_ray h hX)

/-- When the factor is constant the unscaled probe has a signed, finite limit. -/
theorem tendsto_antipodal_of_constant_separated {l : Part → ℝ}
    (h : Separated ν Δ B z (constantNormalization D l) (correlations G) integerMesh)
    (hm : ∀ (j : Fin 2 → Fin 2) (x : Config 2 2), Function.Injective x →
      G 2 (.inl ∘ j) x = K 2 j x) (hG : HasStressThreePoint G Δ)
    (hK : UnitTwoPoint K Δ) (hd : 0 < Δ) {c : Part} {X : Observable} (hX : Admissible c X)
    (hl : l c ≠ 0) :
    Tendsto (antipodal ν Δ c X) atTop (𝓝 (l c * D.coefficient c X)) := by
  have ht := tendsto_antipodal_div_factor h hm hG hK hd hX
  exact (ht.const_mul (l c)).congr fun _ => mul_div_cancel₀ _ hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
