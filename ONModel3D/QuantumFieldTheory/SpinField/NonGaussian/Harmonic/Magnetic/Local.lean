module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Weight

/-! Transfer the error for a lattice reading to the limiting field on arbitrary unit bumps. No choice of the bump shapes is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic

open Filter MeasureTheory QFTInfra.Foundation Spatial
open Critical (Spacing RealTest windowPair componentTest)
open OrderedPhase (samplePoint)
open OrderedPhase.Rotation (averaged gridAverage)
open Volume (density mass)
open scoped Topology
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {F : Spacing → SpinConfiguration 2 → Field 2}
    {v : ℕ → ℕ} {η : ℝ} {i : ℕ} {f g : RealTest}

open Critical (spinMoment sampleCoeff gridMass)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
variable {k : ℕ} {X : Config 2 k} {l : Fin k → Fin 2} {w : Fin k → RealTest}
    {t ε A : ℝ}

def Local (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ → ℕ)
    (l : Fin k → Fin 2) (X : Config 2 k) (A : ℝ) : Prop :=
  ∀ ε > 0, ∃ t : ℝ, 0 < t ∧ ∀ᶠ n in atTop, ∀ x : Fin k → Site,
    dist (point (v n) ∘ x) X ≤ t → |response ν (v n) l x - A| ≤ ε

theorem Local.comp (u : Local ν v l X A) {p : ℕ → ℕ} (hp : Tendsto p atTop atTop) :
    Local ν (v ∘ p) l X A := by
  intro ε hε
  obtain ⟨t,ht,hh⟩ := u ε hε
  exact ⟨t,ht,hp.eventually hh⟩

theorem smear_bound (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (ht : 0 ≤ t) (hw : ∀ j, IsUnitBumpAt (w j) (X j) t)
    (hr : ∀ x : Fin k → Site, dist (point i ∘ x) X ≤ t → |response ν i l x - A| ≤ ε) :
    |(convert ν i)^k * smear (ν.map (F (mesh i))) l w -
      (∏ j, gridMass (mesh i) (w j)) * A| ≤
      (∏ j, gridMass (mesh i) (w j)) * ε := by
  have hm := weight_sum i w
  apply le_of_tendsto_of_tendsto
    (((weighted hν hF i l w).sub (hm.mul_const A)).abs) (hm.mul_const ε)
  refine .of_forall fun r => ?_
  simp only [Finset.sum_mul,← Finset.sum_sub_distrib,← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  obtain ⟨hp,hs⟩ := weight_loc ht hw i x
  rw [abs_mul,abs_of_nonneg hp]
  by_cases hx : weight i w x = 0
  · simp [hx]
  exact mul_le_mul_of_nonneg_left (hr _ (hs hx)) hp

def Located (μ : FieldLaw 2) (c : ℝ) (l : Fin k → Fin 2) (X : Config 2 k) (A : ℝ) :=
  ∀ ε > 0, ∃ t : ℝ, 0 < t ∧ ∀ w : Fin k → RealTest, (∀ j, IsUnitBumpAt (w j) (X j) t) →
    |c^k * smear μ l w - A| ≤ ε

theorem Local.located (u : Local ν v l X A) (h : Limit.Joint ν η atTop v) (hη : 0 ≤ η)
    (hF : IsNormalized ν F) (hl : HasFieldLimit atTop (fun j => ν.map (F (mesh (v j)))) μ) :
    Located μ (normal ν v) l X A := by
  intro ε hε
  obtain ⟨t,ht,hr⟩ := u ε hε
  refine ⟨t,ht,fun w hw => ?_⟩
  have hm : Tendsto (fun n => ∏ j, gridMass (mesh (v n)) (w j)) atTop (𝓝 1) := by
    simpa only [Function.comp_apply,fun j => (hw j).mass,Finset.prod_const_one] using
      tendsto_finsetProd Finset.univ (fun j _ => Critical.tendsto_gridMass (vanishing h.grows) (w j))
  have hd := (hl.2 k (fun j => componentTest (l j) (w j))).2.2
  have hc := (((convert_limit h hη).pow k).mul hd)
  simpa only [one_mul,smear] using le_of_tendsto_of_tendsto
    ((hc.sub (hm.mul_const A)).abs) (hm.mul_const ε)
    (hr.mono fun _ hh => smear_bound h.free hF ht.le hw hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic
end
