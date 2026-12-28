module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Arc.Pairing

/-! At first relative order the pairing may be frozen at its positive
constant term. Correct the formal coefficients of the force so that
their product with the frozen pairing is unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open IsLocalRing MvPowerSeries Module UniqueCFT.Rigidity UniqueCFT.Rigidity.Arc

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- In each finite order one matrix must work for every test of that
order or lower. The force need not converge. -/
def FormalPairingTest (F : ι → MvPowerSeries ι ℂ) (B : ι → ι → ℂ) : Prop :=
  ∀ N : ℕ, ∃ g : ι → ι → MvPowerSeries ι ℂ,
    (∀ i j, constantCoeff (g i j) = B i j) ∧
    ∀ n ≤ N, ∀ φ : MvPowerSeries ι ℂ →ₐ[ℂ] Jet ℂ n, IsLocalHom φ →
      (∀ i, φ (F i) = 0) → ∀ i j, φ (skewDerivative g F i j) = 0

variable {F : ι → MvPowerSeries ι ℂ} {h : κ → MvPowerSeries ι ℂ}
    {U : ι → κ → MvPowerSeries ι ℂ} {B : ι → ι → ℂ}

theorem FormalPairingTest.linear (ht : FormalPairingTest F B)
    (hF : ∀ i, F i = ∑ k, U i k * h k)
    (hint : ∀ k, Dependent F (h k))
    (hgen : ∀ x, Dependent F x → x ∈ Ideal.span (Set.range h)) :
    ∃ L : ι → κ → MvPowerSeries ι ℂ,
      (∀ i k, constantCoeff (L i k) = ∑ l, B i l * constantCoeff (U l k)) ∧
      ∀ i j, skewDerivative L h i j ∈ Ideal.span (Set.range h) := by
  have : IsDomain (MvPowerSeries ι ℂ) := NoZeroDivisors.to_isDomain _
  obtain ⟨g,hg,hjet⟩ := Arc.formal F (fun l j => pderiv j (F l)) B ht
  let L := fun i k => ∑ l, g i l * U l k
  refine ⟨L,fun i k => by simp only [L,map_sum,map_mul,hg],?_⟩
  intro i j
  apply hgen
  apply dependent_of_jets (residual_series ι)
  intro n φ hl hz
  have hh := jet_zero_of_replacement (f := F) hint (fun _ => by rw [sub_self]; exact zero_mem _)
    φ hl hz
  have hk : ∀ k, φ (h k) = 0 := fun k => hh _ (Ideal.subset_span (Set.mem_range_self k))
  exact (skewDerivative_in_jet (g := g) (L := L) φ hk hF (fun _ _ => rfl) i j).symm.trans
    (hjet n φ hl hz i j)

variable [DecidableEq ι]

theorem right_inverse_of_positive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Basis ι ℝ E) {A : E →L[ℝ] E →L[ℝ] ℝ} (hp : ∀ u : E, u ≠ 0 → 0 < A u u) :
    ∃ P : ι → ι → ℂ, ∀ i j, (∑ l, (A (b l) (b i) : ℂ) * P l j) =
      if i = j then 1 else 0 := by
  let T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    (LinearMap.pi fun i => (A.flip (b i)).toLinearMap).comp b.equivFun.symm.toLinearMap
  have hi : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    by_contra hn
    have hu : b.equivFun.symm v ≠ 0 := (map_ne_zero_iff _ b.equivFun.symm.injective).mpr hn
    have he : (A (b.equivFun.symm v)).toLinearMap = 0 := by
      apply b.ext
      intro i
      exact congrFun hv i
    have hz : A (b.equivFun.symm v) (b.equivFun.symm v) = 0 :=
      DFunLike.congr_fun he (b.equivFun.symm v)
    exact (hp _ hu).ne hz.symm
  choose P hP using fun j => LinearMap.surjective_of_injective hi (Pi.single j 1)
  refine ⟨fun l j => (P j l : ℂ),?_⟩
  intro i j
  have h : A (b.equivFun.symm (P j)) (b i) = (Pi.single j 1 : ι → ℝ) i := congrFun (hP j) i
  rw [Basis.equivFun_symm_apply] at h
  simp only [map_sum,sum_apply,map_smul,smul_apply,smul_eq_mul,Pi.single_apply] at h
  simpa only [Complex.ofReal_sum,Complex.ofReal_mul,apply_ite Complex.ofReal,
    Complex.ofReal_one,Complex.ofReal_zero,mul_comm] using congrArg Complex.ofReal h

theorem FormalPairingTest.freeze (ht : FormalPairingTest F B)
    (hP : ∃ P : ι → ι → ℂ, ∀ i j, (∑ l, B i l * P l j) = if i = j then 1 else 0)
    (hF : ∀ i, F i = ∑ k, U i k * h k)
    (hint : ∀ k, Dependent F (h k))
    (hgen : ∀ x, Dependent F x → x ∈ Ideal.span (Set.range h)) :
    ∃ V : ι → κ → MvPowerSeries ι ℂ,
      (∀ i k, constantCoeff (V i k) = constantCoeff (U i k)) ∧
      ∀ i j, skewDerivative (fun i k => ∑ l, C (B i l) * V l k) h i j ∈
        Ideal.span (Set.range h) := by
  obtain ⟨P,hP⟩ := hP
  obtain ⟨L,hL,hsk⟩ := ht.linear hF hint hgen
  let d := fun i k => L i k - ∑ l, C (B i l) * U l k
  have hd (i : ι) (k : κ) : constantCoeff (d i k) = 0 := by
    simp only [d,map_sub,map_sum,map_mul,constantCoeff_C,hL,sub_self]
  let V := fun i k => U i k + ∑ j, C (P i j) * d j k
  have hP' (i j : ι) :
      (∑ l, C (B i l) * C (P l j) : MvPowerSeries ι ℂ) = if i = j then 1 else 0 := by
    simp_rw [← map_mul,← map_sum,hP]
    simp only [apply_ite C,map_one,map_zero]
  have he : (fun i k => ∑ l, C (B i l) * V l k) = L := by
    funext i k
    simp only [V,mul_add,Finset.sum_add_distrib,Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul,hP']
    simp [ite_mul,d]
  refine ⟨V,fun i k => ?_,?_⟩
  · simp only [V,map_add,map_sum,map_mul,hd,mul_zero,Finset.sum_const_zero,add_zero]
  · rw [he]
    exact hsk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
end
