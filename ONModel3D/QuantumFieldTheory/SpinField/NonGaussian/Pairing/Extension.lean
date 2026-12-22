module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Fourth
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Rotation.Continuity
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Density.Extension
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Component

/-! Continuity extends the word identities from nonnegative to signed
real tests. A final coordinate expansion admits any vector test in each
slot, with no constraint on the relative directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing

open Critical Filter MeasureTheory

variable {μ : FieldLaw 2} {M : MomentFamily 2} {n : ℕ}

theorem continuous_component_wick (hm : RepresentsMoments μ M) (l : Fin n → Fin 2) :
    Continuous (fun f : Fin n → RealTest =>
      wickMoment μ (fun i => componentTest (l i) (f i))) := by
  let C (f : Fin n → RealTest) (i j : Fin n) :=
    ∫ ω, ω (componentTest (l i) (f i)) * ω (componentTest (l j) (f j)) ∂μ.toMeasure
  have hc (i j : Fin n) : Continuous (fun f => C f i j) := by
    have hp : Continuous (fun f : Fin n → RealTest => ![f i,f j]) := by
      apply continuous_pi
      intro k
      fin_cases k
      · exact continuous_apply i
      · exact continuous_apply j
    simpa only [C,Function.comp_def,mixedMoment,Fin.prod_univ_two,
      Matrix.cons_val_zero,Matrix.cons_val_one] using
        (continuous_component_moment hm ![l i,l j]).comp hp
  exact continuous_iff_continuousAt.mpr fun f => tendsto_pairSum (C := C) (D := C f)
    (fun i j => (hc i j).continuousAt) Finset.univ

/-- With the word fixed, density is used only for the scalar tests. -/
theorem IntegrableWords.gap_signed (h : IntegrableWords μ) (hm : RepresentsMoments μ M)
    (l : Fin n → Fin 2)
    (hz : ∀ f : Fin n → RealTest, (∀ i x, 0 ≤ f i x) →
      h.gap n (fun i => componentTest (l i) (f i)) = 0)
    (f : Fin n → RealTest) : h.gap n (fun i => componentTest (l i) (f i)) = 0 := by
  let T (i : Fin n) : RealTest →L[ℝ] SpinTest 2 :=
    SchwartzMap.postcompCLM
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (l i) (1 : ℝ)))
  let P := (h.gap n).compLinearMap (fun i => (T i).toLinearMap)
  have hc : Continuous P :=
    (continuous_component_wick hm l).sub (continuous_component_moment hm l)
  exact LeeYang.multilinear_eq_zero_of_nonneg P hc hz f

/-- A joint identity for all vector-valued probes at the specified order. -/
theorem IntegrableWords.vector_wick (h : IntegrableWords μ) (hb : WordBound μ)
    (hm : RepresentsMoments μ M)
    (hd : ∀ f : RealTest, (∀ x, 0 ≤ f x) → h.gap n (fun _ => componentTest 0 f) = 0)
    (g : Fin n → SpinTest 2) : mixedMoment μ g = wickMoment μ g := by
  have hz (l : Fin n → Fin 2) (f : Fin n → RealTest) :
      h.gap n (fun i => componentTest (l i) (f i)) = 0 :=
    h.gap_signed hm l (fun _ hf => h.gap_word hb hf (h.gap_axis hb hd hf) l) f
  suffices h0 : h.gap n g = 0 from (sub_eq_zero.mp h0).symm
  let v (i : Fin n) (a : Fin 2) := componentTest (N := 2) a (projectTest (N := 2) a (g i))
  have he : g = fun i => ∑ a, v i a := funext fun i => (sum_component_project (g i)).symm
  rw [he,(h.gap n).map_sum v]
  exact Finset.sum_eq_zero fun l _ => hz l (fun i => projectTest (N := 2) (l i) (g i))

/-- Fourth-order factorization on arbitrary signed vector tests in the
given limit. The same statement applies to mixed component words. -/
theorem vector_four_of_diagonal {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Spacing → SpinConfiguration 2 → Field 2} {a : ℕ → Spacing}
    {W : QFTInfra.WightmanAxiom.JointDistribution 2 (Fin 2)}
    (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (hl : IsSpinLimit ν F a μ M W) (hd : DiagonalWick μ) (g : Fin 4 → SpinTest 2) :
    mixedMoment μ g = wickSum (fun i j => ∫ ω, ω (g i) * ω (g j) ∂μ.toMeasure) := by
  have h := integrableWords_of_limit hl.convergence
  have hb := limit_wordBound hν hF hl.mesh hl.convergence
  exact (h.vector_wick hb hl.moments (gap_four_diagonal h hd) g).trans (wickMoment_four μ g)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing
end
