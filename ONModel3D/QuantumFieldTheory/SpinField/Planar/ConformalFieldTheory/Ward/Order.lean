module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward.Window
public import UniqueCFT.Conformal.Tube.Ordered
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier

/-! Low orders, parity and choice of chamber. The global spin reflection
kills odd products even when their component labels differ. No permutation
of a fixed mixed kernel is used to pass between time orderings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward

open Critical Critical.Interaction Scaling Scaling.FirstZero.Ball MeasureTheory
open QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open UniqueCFT.Tube (ordered_injective ordered_nonempty ordered_open)

variable {μ : FieldLaw 2} {M : MomentFamily 2} {K : Kernel 2} {Δ : ℝ}
    {n : ℕ} {l : Fin n → Fin 2} {U : Set (Config 2 n)}

theorem TestedOn.scale (h : TestedOn μ Δ l U) (c : ℝ) :
    TestedOn (μ.map fun ω => c • ω) Δ l U := by
  intro f hf hd hu g hg
  simp only [RealWord, mixedMoment_map_smul, ← Finset.mul_sum]
  exact mul_eq_zero_of_right _ (h f hf hd hu g hg)

theorem Tested.scale (h : Tested μ Δ l) (c : ℝ) :
    Tested (μ.map fun ω => c • ω) Δ l := by
  obtain ⟨x, V, hx, hV, h⟩ := h
  exact ⟨x, V, hx, hV, h.scale c⟩

/-- A single positive time ordering supplies a nonempty open patch. -/
theorem TestedOn.ordered (h : TestedOn μ Δ l (orderedPositiveTimeRegion 2 n)) :
    Tested μ Δ l := by
  obtain ⟨x, hx⟩ := ordered_nonempty n
  exact ⟨x, _, ordered_injective hx, (ordered_open n).mem_nhds hx, h⟩

private theorem reflection (ho : OrthogonalLaw μ) :
    μ.map (fun ω => (-1 : ℝ) • ω) = μ := by
  let V : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2 := LinearIsometryEquiv.neg ℝ
  let R : SpinTest 2 →L[ℝ] SpinTest 2 :=
    SchwartzMap.postcompCLM V.toContinuousLinearEquiv.toContinuousLinearMap
  have he : (fun ω : Field 2 => (-1 : ℝ) • ω) = fun ω => ω.comp R := by
    funext ω
    ext f
    have hf : R f = -f := SchwartzMap.ext fun _ => rfl
    rw [smul_apply, smul_eq_mul, neg_one_mul, ContinuousLinearMap.comp_apply, hf, map_neg]
  rw [he]
  exact ho V

theorem testedOn_odd (ho : OrthogonalLaw μ) (hn : Odd n) (l : Fin n → Fin 2)
    (U : Set (Config 2 n)) : TestedOn μ Δ l U := by
  intro f _ _ _ g _
  refine Finset.sum_eq_zero fun i _ => ?_
  let v := Function.update f i (g i)
  have he := mixedMoment_map_smul μ (-1) (fun j => componentTest (l j) (v j))
  rw [reflection ho, hn.neg_one_pow, neg_one_mul] at he
  exact neg_eq_self.mp he.symm

/-- With internal symmetry and a separated representation the only
remaining checks are at even orders at least four. -/
theorem higher (ha : Analytic K) (hs : Similar K Δ) (ho : OrthogonalLaw μ)
    (hm : RepresentsMoments μ M) (hk : RepresentsSeparated M K)
    (hg : ∀ n, 4 ≤ n → Even n → ∀ l, Germ Δ (K n l)) : Conformal K Δ := by
  apply conformal ha hs
  intro n l
  rcases Nat.even_or_odd n with he | hn
  · by_cases hn : 4 ≤ n
    · exact hg n hn he l
    obtain ⟨k, hk⟩ := he
    exact of_low_order ha hs l (by omega)
  exact (testedOn_odd ho hn l (orderedPositiveTimeRegion 2 n)).ordered.germ hm hk

theorem conformal_iff_tested (ha : Analytic K) (hs : Similar K Δ) (ho : OrthogonalLaw μ)
    (hm : RepresentsMoments μ M) (hk : RepresentsSeparated M K) :
    Conformal K Δ ↔ ∀ n : ℕ, 4 ≤ n → Even n → ∀ l : Fin n → Fin 2, Tested μ Δ l := by
  constructor
  · exact fun hc n _ _ l => (tested_iff_germ hm hk l).mpr (of_conformal ha hc n l)
  · exact fun ht => higher ha hs ho hm hk fun n hn he l => (ht n hn he l).germ hm hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward
end
