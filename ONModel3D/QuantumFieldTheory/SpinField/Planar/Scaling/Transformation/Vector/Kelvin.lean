module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Vector.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Kelvin.Moment

/-! Kelvin inversion of a finite family of vector tests. Both coordinates
use one scalar action, including when their supports overlap. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Vector

open Critical Critical.Interaction FirstZero MeasureTheory QFTInfra.Foundation
open UniqueCFT.Kelvin (Good)

variable {μ : FieldLaw 2} {K : Kernel 2} {Δ : ℝ} {n : ℕ}
  {T : RealTest →ₗ[ℝ] RealTest}

theorem project_good {f : SpinTest 2} (hf : HasCompactSupport ⇑f) (h0 : 0 ∉ tsupport ⇑f)
    (j : Fin 2) : Good (projectTest (N := 2) j f) :=
  ⟨hasCompactSupport_projectTest hf j, fun hx => h0 (tsupport_projectTest_subset (N := 2) j f hx)⟩

theorem lift_inversion (ht : Ball.Acts Δ T) {f : SpinTest 2}
    (hf : HasCompactSupport ⇑f) (h0 : 0 ∉ tsupport ⇑f) :
    HasCompactSupport ⇑(lift T f) ∧ 0 ∉ tsupport ⇑(lift T f) ∧
      ∀ x : Point 2, lift T f x = radius x ^ (2 * Δ - 6) • f ((radius x ^ 2)⁻¹ • x) := by
  have hg (j : Fin 2) := ht.good (project_good hf h0 j)
  refine ⟨?_, ?_, ?_⟩
  · change IsCompact (tsupport ⇑(lift T f))
    rw [lift_support]
    exact isCompact_iUnion fun j => (hg j).1.isCompact
  · rw [lift_support]
    intro hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
    exact (hg j).2 hj
  · intro x
    apply PiLp.ext
    intro j
    exact (DFunLike.congr_fun (project_lift T f j) x).trans (ht _ (project_good hf h0 j) x)

/-- The real component moments suffice on the punctured space.
All test combinations in the characteristic function remain there. -/
theorem map_inversion (hm : RegularLaw μ) (ht : Ball.Acts Δ T)
    (he : ∀ {k : ℕ} (l : Fin k → Fin 2) (u : Fin k → RealTest), (∀ i, Good (u i)) →
      Ball.RealWord μ l u = Ball.RealWord μ l (T ∘ u))
    (f : Fin n → SpinTest 2) (hf : ∀ i, HasCompactSupport ⇑(f i))
    (h0 : ∀ i, 0 ∉ tsupport ⇑(f i)) :
    μ.toMeasure.map (fun ω i => ω (f i)) = μ.toMeasure.map (fun ω i => ω (lift T (f i))) :=
  map_eq hm {0}ᶜ T
    (fun _ hu hs => (ht.good ⟨hu, Set.subset_compl_singleton_iff.mp hs⟩).1)
    (fun l u hu => he l u fun i =>
      ⟨(hu i).1, Set.subset_compl_singleton_iff.mp (hu i).2⟩)
    f hf (fun i => Set.subset_compl_singleton_iff.mpr (h0 i))

/-- Conformal kernels representing all compactly supported moments
give Kelvin covariance of the joint law of the vector smearings. -/
theorem inversion (hm : RegularLaw μ) (hK : Conformal K Δ)
    (hM : ∀ k l (u : Fin k → RealTest), (∀ i, HasCompactSupport ⇑(u i)) →
      Ball.RealWord μ l u = Ball.integrate (K k l) u)
    (f : Fin n → SpinTest 2) (hf : ∀ i, HasCompactSupport ⇑(f i))
    (h0 : ∀ i, 0 ∉ tsupport ⇑(f i)) :
    ∃ g : Fin n → SpinTest 2,
      μ.toMeasure.map (fun ω i => ω (f i)) = μ.toMeasure.map (fun ω i => ω (g i)) ∧
      ∀ i, g i 0 = 0 ∧ ∀ x : Point 2, x ≠ 0 →
        g i x = radius x ^ (2 * Δ - 6) • f i ((radius x ^ 2)⁻¹ • x) := by
  obtain ⟨T, ht⟩ := Ball.exists_action Δ
  refine ⟨fun i => lift T (f i), map_inversion hm ht (Kelvin.realWord_eq hK hM ht) f hf h0, ?_⟩
  intro i
  have hg := lift_inversion ht (hf i) (h0 i)
  exact ⟨image_eq_zero_of_notMem_tsupport hg.2.1, fun x _ => hg.2.2 x⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Vector
