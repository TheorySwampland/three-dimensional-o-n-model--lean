module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Sharp.Word
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Atom.Dense
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Tactic.FinCases

/-! Time-zero real spin monomials span a dense subspace for every plane law. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Sharp

open MeasureTheory Set StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (Bit place)
open Equator.Plane.Bridge (Row area hit agree measurable_hit)
open Light.Plane (Whole atom atom_ae atom_dense)
open scoped Pointwise Topology

private abbrev PlaneConfig := Sweep.Site → Spin 2

private def restrictPlane (σ : SpinConfiguration 2) : PlaneConfig := fun z => σ (place z)

private def extendPlane (ω : PlaneConfig) : SpinConfiguration 2 := fun x => ω ![x 1, x 2]

private theorem continuous_restrictPlane : Continuous restrictPlane :=
  continuous_pi fun z => continuous_apply (place z)

private theorem continuous_extendPlane : Continuous extendPlane :=
  continuous_pi fun x => continuous_apply ![x 1, x 2]

private theorem extend_restrict_at (σ : SpinConfiguration 2) (z : Sweep.Site) :
    extendPlane (restrictPlane σ) (place z) = σ (place z) := by
  have he : ![place z 1, place z 2] = z := by
    funext i
    fin_cases i <;> rfl
  unfold extendPlane restrictPlane
  rw [he]

private def coord (a : Fin 2 × Sweep.Site) : C(PlaneConfig, ℂ) :=
  ⟨fun ω => ((ω a.2).val a.1 : ℂ), Complex.continuous_ofReal.comp
    ((EuclideanSpace.proj a.1).continuous.comp
      ((continuous_subtypeVal : Continuous (fun v : Spin 2 => v.val)).comp (continuous_apply a.2)))⟩

private def monomial : Letters → C(PlaneConfig, ℂ)
  | [] => 1
  | a :: w => coord a * monomial w

private theorem monomial_read (w : Letters) (σ : SpinConfiguration 2) :
    monomial w (restrictPlane σ) = ((flat w).read σ : ℂ) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change ((σ (place a.2)).val a.1 : ℂ) * monomial w (restrictPlane σ) =
      (((σ (place a.2)).val a.1 * (flat w).read σ : ℝ) : ℂ)
    rw [Complex.ofReal_mul, ih]

private theorem monomial_append (w v : Letters) : monomial (w ++ v) = monomial w * monomial v := by
  induction w with
  | nil => simp [monomial]
  | cons a w ih => simp only [List.cons_append, monomial, ih, mul_assoc]

private theorem star_monomial (w : Letters) : star (monomial w) = monomial w := by
  induction w with
  | nil => simp [monomial]
  | cons a w ih =>
    have ha : star (coord a) = coord a := by
      ext ω
      simp [coord, ContinuousMap.star_apply]
    simpa only [monomial, star_mul, ha, ih] using (mul_comm (monomial w) (coord a))

private theorem monomial_dense :
    Dense (Submodule.span ℂ (range monomial) : Set C(PlaneConfig, ℂ)) := by
  let M : Submonoid C(PlaneConfig, ℂ) :=
    { carrier := range monomial
      one_mem' := ⟨[], rfl⟩
      mul_mem' := by
        rintro _ _ ⟨w, rfl⟩ ⟨v, rfl⟩
        exact ⟨w ++ v, monomial_append w v⟩ }
  let A := StarAlgebra.adjoin ℂ (M : Set C(PlaneConfig, ℂ))
  have hstar : star (M : Set C(PlaneConfig, ℂ)) ⊆ M := by
    intro f hf
    change star f ∈ range monomial at hf
    obtain ⟨w, hw⟩ := hf
    change f ∈ range monomial
    exact ⟨w, by rw [← star_monomial w, hw, star_star]⟩
  have hspan : A.toSubalgebra.toSubmodule = Submodule.span ℂ (range monomial) := by
    change A.toSubalgebra.toSubmodule = Submodule.span ℂ (M : Set C(PlaneConfig, ℂ))
    rw [StarAlgebra.adjoin_eq_span, union_eq_left.mpr hstar, M.closure_eq]
  have hsep : A.SeparatesPoints := by
    intro ω η hne
    obtain ⟨z, hz⟩ : ∃ z : Sweep.Site, ω z ≠ η z := by
      by_contra! h
      exact hne (funext h)
    obtain ⟨i, hi⟩ : ∃ i : Fin 2, (ω z).val i ≠ (η z).val i := by
      by_contra! h
      exact hz (Subtype.ext (PiLp.ext h))
    have hc : coord (i, z) ∈ (M : Set C(PlaneConfig, ℂ)) := by
      refine ⟨[(i, z)], ?_⟩
      simp [monomial]
    exact ⟨coord (i, z), ⟨coord (i, z), StarAlgebra.mem_adjoin_of_mem ℂ hc, rfl⟩,
      fun he => hi (Complex.ofReal_injective he)⟩
  have hA := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  rw [← hspan]
  intro f
  change f ∈ A.topologicalClosure
  rw [hA]
  exact StarSubalgebra.mem_top

private theorem plane_hit {s : Finset Bit} (x : Row s) :
    hit x = restrictPlane ⁻¹' (extendPlane ⁻¹' hit x) := by
  ext σ
  change σ ∈ hit x ↔ extendPlane (restrictPlane σ) ∈ hit x
  apply agree _ x
  intro z hz
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
  exact (extend_restrict_at σ j.1).symm

theorem total (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    Dense (Submodule.span ℂ (range (mono ν)) : Set (Whole ν)) := by
  let μ : Measure PlaneConfig := ν.toMeasure.map restrictPlane
  have hμ : MeasurePreserving restrictPlane ν.toMeasure μ :=
    ⟨continuous_restrictPlane.measurable, rfl⟩
  let : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hμ.measurable.aemeasurable).2 inferInstance
  let K₀ := lpMeas ℂ ℂ Recovery.Plane.face 2 ν.toMeasure
  let J : Lp ℂ 2 μ →L[ℂ] Whole ν :=
    K₀.orthogonalProjectionOnto.comp (Lp.compMeasurePreservingₗᵢ ℂ restrictPlane hμ).toContinuousLinearMap
  let T : C(PlaneConfig, ℂ) →L[ℂ] Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ
  let K := Submodule.span ℂ (range (mono ν))
  let L := K.topologicalClosure
  have hclosed : IsClosed (L : Set (Whole ν)) := K.isClosed_topologicalClosure
  have hmono (w : Letters) : J (T (monomial w)) = mono ν w := by
    have he : Lp.compMeasurePreserving restrictPlane hμ (T (monomial w)) = (mono ν w).val := by
      apply Lp.ext
      refine (Lp.coeFn_compMeasurePreserving _ hμ).trans
        ((hμ.quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp μ (monomial w))).trans ?_)
      filter_upwards [mono_ae ν w] with σ hσ
      exact (monomial_read w σ).trans hσ.symm
    change K₀.orthogonalProjectionOnto (Lp.compMeasurePreserving restrictPlane hμ
      (T (monomial w))) = mono ν w
    rw [he, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  have hspan : (Submodule.span ℂ (range monomial)) ≤ L.comap (J.comp T).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, rfl⟩
    change J (T (monomial w)) ∈ L
    rw [hmono]
    exact K.le_topologicalClosure (Submodule.subset_span ⟨w, rfl⟩)
  have hdense : DenseRange T :=
    ContinuousMap.toLp_denseRange ℂ μ ℂ (by norm_num : (2 : ENNReal) ≠ ⊤)
  have hJ (f : Lp ℂ 2 μ) : J f ∈ L := by
    apply closure_minimal _ (hclosed.preimage J.continuous) (hdense f)
    rintro _ ⟨g, rfl⟩
    exact closure_minimal hspan (hclosed.preimage (J.comp T).continuous) (monomial_dense g)
  have hAtom {s : Finset Bit} (x : Row s) : atom ν x ∈ L := by
    let A := extendPlane ⁻¹' hit x
    have hA : MeasurableSet A := (measurable_hit x).preimage continuous_extendPlane.measurable
    let f := indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℂ)
    have hc : Lp.compMeasurePreserving restrictPlane hμ f = (atom ν x).val := by
      apply Lp.ext
      have ha : ⇑f =ᵐ[μ] A.indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
      refine (Lp.coeFn_compMeasurePreserving _ hμ).trans
        ((hμ.quasiMeasurePreserving.ae_eq_comp ha).trans ?_)
      filter_upwards [atom_ae ν x] with σ hσ
      have hσA : σ ∈ hit x ↔ restrictPlane σ ∈ A := by
        rw [plane_hit x]
        rfl
      change A.indicator (fun _ => (1 : ℂ)) (restrictPlane σ) = (atom ν x).val σ
      rw [hσ]
      by_cases hm : σ ∈ hit x
      · simp [hm, hσA.mp hm]
      · have hn : restrictPlane σ ∉ A := fun h => hm (hσA.mpr h)
        simp [hm, hn]
    have he := hJ f
    change K₀.orthogonalProjectionOnto (Lp.compMeasurePreserving restrictPlane hμ f) ∈ L at he
    rwa [hc, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] at he
  have hfull : ⊤ ≤ L := by
    rw [← atom_dense ν]
    refine Submodule.topologicalClosure_minimal _ ?_ hclosed
    apply Submodule.span_le.mpr
    rintro _ ⟨_, x, rfl⟩
    exact hAtom x
  intro f
  exact hfull (Submodule.mem_top : f ∈ (⊤ : Submodule ℂ (Whole ν)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Sharp
end
