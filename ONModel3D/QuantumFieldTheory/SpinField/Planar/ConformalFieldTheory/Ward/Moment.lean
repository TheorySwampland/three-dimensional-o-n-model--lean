module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read
public import UniqueCFT.Conformal.DistributionProduct

/-! Differentiate a product of real component tests, one slot at a time.
The derivative does not enlarge the supports. Thus the separated
representation suffices to move the variation to the kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward

open Critical Critical.Interaction Scaling.FirstZero.Ball Filter MeasureTheory QFTInfra.Foundation
open UniqueCFT (timeWardOperator timeWardVariation wardProduct)
open scoped Topology

variable {μ : FieldLaw 2} {M : MomentFamily 2} {K : Kernel 2} {Δ : ℝ}
    {n : ℕ} {f g : Fin n → RealTest}

/-- The Ward identity tested in a region of configuration space. The region may
constrain relative positions without imposing a common window on the slots. -/
def TestedOn (μ : FieldLaw 2) (Δ : ℝ) (l : Fin n → Fin 2) (U : Set (Config 2 n)) : Prop :=
  ∀ f : Fin n → RealTest, (∀ i, HasCompactSupport ⇑(f i)) → Separate f →
    (∀ y : Config 2 n, (∀ i, y i ∈ tsupport ⇑(f i)) → y ∈ U) →
    ∀ g : Fin n → RealTest, (∀ i x, g i x = timeWardVariation Δ (f i) x) →
      ∑ i, RealWord μ l (Function.update f i (g i)) = 0

/-- It suffices to test a neighborhood of one separated configuration per word. -/
def Tested (μ : FieldLaw 2) (Δ : ℝ) (l : Fin n → Fin 2) : Prop :=
  ∃ (x : Config 2 n) (U : Set (Config 2 n)),
    Function.Injective x ∧ U ∈ 𝓝 x ∧ TestedOn μ Δ l U

private theorem separated_update (hd : Separate f)
    (hg : ∀ i x, g i x = timeWardVariation Δ (f i) x) (i : Fin n) :
    Separate (Function.update f i (g i)) := by
  have hs (j : Fin n) :
      tsupport ⇑(Function.update f i (g i) j) ⊆ tsupport ⇑(f j) := by
    by_cases h : j = i
    · subst j
      rw [Function.update_self, show (g i : Point 2 → ℝ) = _ from funext (hg i)]
      exact UniqueCFT.tsupport_timeWardVariation Δ _
    rw [Function.update_of_ne h]
  exact fun j k hjk => (hd hjk).mono (hs j) (hs k)

private theorem injective_on_product (hd : Separate f) :
    tsupport (wardProduct f) ⊆ {x : Config 2 n | Function.Injective x} := by
  intro x hx i j he
  have hi := UniqueCFT.tsupport_wardProduct f hx
  exact by_contra fun hij => Set.disjoint_left.mp (hd hij) (hi i) (he.symm ▸ hi j)

private theorem integrable_product (hk : RepresentsSeparated M K) (l : Fin n → Fin 2)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hd : Separate f) :
    Integrable (fun x => K n l x * wardProduct f x) := by
  have hc := UniqueCFT.hasCompactSupport_wardProduct hf
  have hs := (hk n l).1.continuousOn.mono (injective_on_product hd)
  have hi := (hs.mul (UniqueCFT.contDiff_wardProduct f).continuous.continuousOn).integrableOn_compact
    (μ := volume) hc
  exact hi.integrable_of_forall_notMem_eq_zero fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport hx]

/-- Exact transpose formula. In three dimensions the divergence in integration
by parts changes the test coefficient 2(Δ−3) into the kernel coefficient 2Δ. -/
theorem sum_eq (hm : RepresentsMoments μ M) (hk : RepresentsSeparated M K)
    (l : Fin n → Fin 2) (hf : ∀ i, HasCompactSupport ⇑(f i)) (hd : Separate f)
    (hg : ∀ i x, g i x = timeWardVariation Δ (f i) x) :
    ∑ i, RealWord μ l (Function.update f i (g i)) =
      integrate (timeWardOperator Δ (K n l)) f := by
  have hc := UniqueCFT.hasCompactSupport_wardProduct hf
  have hp := UniqueCFT.integral_ward_by_parts (S := K n l)
    ((hk n l).1.of_le (by simp)) ((UniqueCFT.contDiff_wardProduct f).of_le (by simp))
    hc (fun _ hx => injective_on_product hd hx) Δ
  refine Eq.trans ?_ hp
  simp_rw [UniqueCFT.jointWardVariation_eq_sum hg, Finset.mul_sum]
  have hc' := UniqueCFT.hasCompactSupport_update hf hg
  have hd' := separated_update hd hg
  rw [integral_finsetSum _ fun i _ => integrable_product hk l (hc' i) (hd' i)]
  exact Finset.sum_congr rfl fun i _ => reading hm hk l _ (hc' i) (hd' i)

theorem testedOn_of_zero (hm : RepresentsMoments μ M) (hk : RepresentsSeparated M K)
    (l : Fin n → Fin 2) {U : Set (Config 2 n)}
    (hz : ∀ y ∈ U, Function.Injective y → timeWardOperator Δ (K n l) y = 0) :
    TestedOn μ Δ l U := by
  intro f hf hd hu g hg
  rw [sum_eq hm hk l hf hd hg]
  apply integral_eq_zero_of_ae
  filter_upwards with y
  change timeWardOperator Δ (K n l) y * wardProduct f y = 0
  by_cases hy : y ∈ tsupport (wardProduct f)
  · rw [hz y (hu y (UniqueCFT.tsupport_wardProduct f hy)) (injective_on_product hd hy), zero_mul]
  exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward
end
