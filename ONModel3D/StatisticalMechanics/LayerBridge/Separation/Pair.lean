module

public import ONModel3D.StatisticalMechanics.Prism.Ends
public import ONModel3D.StatisticalMechanics.LayerChain.Pair

/-! Positive continuous joint densities of separated sections and the
fixed endpoints of an interior update, os/vector/bridge.md, lines 19–35
and 97–105. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation

open MeasureTheory LayerChain Prism

variable {N : ℕ+} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}
    {k : Fin 3} {B : Finset Site}

theorem exists_pair (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ)
    (hB : ∀ x ∈ B, x k = 0) {i l : ℤ} (hil : i < l) :
    ∃ p : C(Pattern N B × Pattern N B,ℝ), (∀ q, 0 < p q) ∧
      ∀ F : C(Pattern N B × Pattern N B,ℝ),
        (∫ σ, F (rowAt k B i σ, rowAt k B l σ) ∂μ.toMeasure) =
          ∫ x, ∫ z, F (x,z) * p (x,z) ∂reference N B ∂reference N B := by
  let a : Site := Pi.single k (l-i)
  have hd : Disjoint B (B.image (fun x => x + a)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨y, hyB, rfl⟩ := Finset.mem_image.mp hy
    have he := hB _ hx
    rw [Pi.add_apply, hB y hyB, show a k = l-i by simp [a]] at he
    omega
  refine ⟨pairDensity β μ B a hd, pairDensity_pos β μ B a hd, fun F => ?_⟩
  have hc : Continuous fun σ => F (shiftRead B 0 σ, shiftRead B a σ) :=
    F.continuous.comp ((continuous_shiftRead _ _).prodMk (continuous_shiftRead _ _))
  have he := integral_translate (Pi.single k i) μ hc
  rw [(translationInvariant_iff _).mp ht] at he
  refine Eq.trans ?_ (he.symm.trans (integral_pairDensity hg hd F))
  have ha : a + Pi.single k i = Pi.single k l := by
    rw [show a = Pi.single k (l-i) from rfl, ← Pi.single_add, sub_add_cancel]
  simp only [rowAt, shiftRead_shift, zero_add, ha]

theorem rowAt_left (hB : ∀ x ∈ B, x k = 0) (t : ℤ) (n : ℕ) (σ : SpinConfiguration N)
    (η : Pattern N (column k B (t+1) n)) :
    rowAt k B t (fillRegion (column k B (t+1) n) σ η) = rowAt k B t σ := by
  apply depends_rowAt
  intro x hx
  rw [fillRegion, dite_eq_right (Finset.disjoint_left.mp (disjoint_front hB t n) hx)]

theorem rowAt_right (hB : ∀ x ∈ B, x k = 0) (t : ℤ) (n : ℕ) (σ : SpinConfiguration N)
    (η : Pattern N (column k B (t+1) n)) :
    rowAt k B (t+n+2) (fillRegion (column k B (t+1) n) σ η) = rowAt k B (t+n+2) σ := by
  have hd : Disjoint (column k B (t+1) n) (level k B (t+n+2)) := by
    rw [show t+(n:ℤ)+2 = t+1+n+1 by omega]
    exact disjoint_last hB (t+1) n
  apply depends_rowAt
  intro x hx
  rw [fillRegion, dite_eq_right (Finset.disjoint_left.mp hd.symm hx)]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation
end
