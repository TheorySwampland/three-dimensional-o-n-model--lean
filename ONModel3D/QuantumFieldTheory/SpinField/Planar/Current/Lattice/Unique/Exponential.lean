module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Window

/-!
# Exponentials generate the functions of a region

Every square-integrable function of finitely many readings of a region
belongs to the space of the region. Conversely the products of readings are
limits of combinations of exponentials: a difference quotient of an
exponential converges to the reading.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Scaling.Collision (HasProducts)
open Stress Stress.Shear.Net
open Stress.Shear.Net.Window (Atom Interior raw placed reflected radial contraction total)
open Stress.Shear.Positive (Magnetic)
open Stress.Multiple.Expansion.Window (Block)
open scoped Topology RealInnerProductSpace
open Stress.Shear.Net.Law (memLp_exp memLp_power inner_toLp)

variable {μ : FieldLaw 2} {U : Set (Point 2)} {a : Block}


/-- A linear combination of the readings of a block. -/
@[expose] def blend (a : Block) (s : Fin a.n → ℝ) : SpinTest 2 := ∑ k, s k • a.tests k

theorem blend_eval (a : Block) (s : Fin a.n → ℝ) (ω : Field 2) :
    ω (blend a s) = ∑ k, s k * ω (a.tests k) := by
  rw [blend, map_sum]
  exact Finset.sum_congr rfl fun k _ => map_smul ω (s k) (a.tests k)

theorem test_support (ha : Within U a) (k : Fin a.n) :
    HasCompactSupport ⇑(a.tests k) ∧ tsupport ⇑(a.tests k) ⊆ U := by
  have hle : Function.support ⇑(a.tests k) ⊆ Function.support ⇑(a.f k) := fun x hx h0 =>
    hx ((componentTest_apply (N := 2) (a.l k) (a.f k) x).trans
      ((congrArg (· • _) (show a.f k x = 0 from h0)).trans (zero_smul ℝ _)))
  exact ⟨(ha k).1.mono hle, (closure_mono hle).trans (ha k).2⟩

theorem blend_support (ha : Within U a) (s : Fin a.n → ℝ) :
    HasCompactSupport ⇑(blend a s) ∧ tsupport ⇑(blend a s) ⊆ U := by
  classical
  have hs (I : Finset (Fin a.n)) : HasCompactSupport ⇑(∑ k ∈ I, s k • a.tests k) ∧
      tsupport ⇑(∑ k ∈ I, s k • a.tests k) ⊆ U := by
    induction I using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact ⟨HasCompactSupport.zero, by simp⟩
    | @insert k I hk ih =>
      rw [Finset.sum_insert hk]
      refine ⟨((test_support ha k).1.smul_left (f := fun _ => s k)).add ih.1, ?_⟩
      refine (tsupport_add ⇑(s k • a.tests k) ⇑(∑ j ∈ I, s j • a.tests j)).trans
        (Set.union_subset ?_ ih.2)
      exact (tsupport_smul_subset_right (fun _ => s k) ⇑(a.tests k)).trans (test_support ha k).2
  exact hs Finset.univ

/-- A function orthogonal to the region is orthogonal to powers of readings. -/
theorem power_orthogonal (hm : HasProducts μ) (ha : Within U a) (s : Fin a.n → ℝ) (n : ℕ)
    {u : Space μ} (hu : ∀ P ∈ regionSpace hm U, ⟪u,P⟫ = 0) :
    (∫ ω, u ω * ω (blend a s) ^ n ∂μ.toMeasure) = 0 := by
  have hp := memLp_power hm (blend a s) n
  rw [← inner_toLp u hp]
  refine hu _ ?_
  let b (p : Fin n → Fin a.n) : Block := ⟨n, fun i => a.l (p i), fun i => a.f (p i)⟩
  have he : hp.toLp _ = ∑ p : Fin n → Fin a.n, (∏ i, s (p i)) • raw hm (b p) := by
    apply Lp.ext
    have hsum := Lp.coeFn_fun_finsetSum (Finset.univ : Finset (Fin n → Fin a.n))
      fun p => (∏ i, s (p i)) • raw hm (b p)
    have hall : ∀ᵐ ω ∂μ.toMeasure, ∀ p : Fin n → Fin a.n,
        ((∏ i, s (p i)) • raw hm (b p) : Space μ) ω = (∏ i, s (p i)) * ∏ i, ω ((b p).tests i) := by
      refine ae_all_iff.mpr fun p => ?_
      filter_upwards [Lp.coeFn_smul (∏ i, s (p i)) (raw hm (b p)), Law.product_ae hm (b p).tests]
        with ω h₁ h₂
      exact h₁.trans (congrArg (_ * ·) h₂)
    filter_upwards [hp.coeFn_toLp, hsum, hall] with ω h₁ h₂ h₃
    rw [h₁, h₂, blend_eval, Fintype.sum_pow]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [h₃ p, Finset.prod_mul_distrib]
    rfl
  rw [he]
  exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (raw_mem hm fun i => ha (p i))

/-- Every square-integrable function of finitely many readings lies in the region space. -/
theorem table_mem (hm : Scaling.FirstZero.RegularLaw μ) (ha : Within U a) {F : (Fin a.n → ℝ) → ℝ}
    (hF : Measurable F) (hP : MemLp (fun ω => F fun k => ω (a.tests k)) 2 μ.toMeasure) :
    hP.toLp _ ∈ regionSpace hm.products U := by
  have hc : IsClosed (regionSpace hm.products U : Set (Space μ)) :=
    Submodule.isClosed_topologicalClosure _
  rw [← hc.submodule_topologicalClosure_eq, ← Submodule.orthogonal_orthogonal_eq_closure]
  refine (Submodule.mem_orthogonal _ _).mpr fun u hu => ?_
  have hu' : ∀ P ∈ regionSpace hm.products U, ⟪u,P⟫ = 0 := fun P hPm => by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).mp hu P hPm
  have hproj (L : StrongDual ℝ (Fin a.n → ℝ)) (ω : Field 2) :
      L (fun k => ω (a.tests k)) = ω (blend a fun k => L (Pi.single k 1)) := by
    rw [blend_eval, ← L.sum_comp_single]
    refine Finset.sum_congr rfl fun k _ => ?_
    change L (Pi.single k (ω (a.tests k))) = _
    rw [show Pi.single k (ω (a.tests k)) = ω (a.tests k) • (Pi.single k 1 : Fin a.n → ℝ) by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]
  rw [inner_toLp]
  refine Law.integral_mul_eq_zero (Lp.stronglyMeasurable u).measurable (Lp.memLp u)
    (X := fun ω k => ω (a.tests k)) (Measurable.of_eval fun k => (continuous_eval_const _).measurable)
    (fun L => ?_) (fun L n => ?_) (fun L n => ?_) hF hP
  · simp_rw [hproj L]
    exact memLp_exp hm (blend_support ha _).1
  · simp_rw [hproj L]
    exact memLp_power hm.products _ n
  · simp_rw [hproj L]
    exact power_orthogonal hm.products ha _ n hu'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique
end
