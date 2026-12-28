module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Gain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Merge.Energy

/-! A white extension converts residual predictive energy into the exact loss of the retained projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ProbabilityTheory ENNReal

open StatisticalMechanics Critical NonGaussian Posterior
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.PhaseDiagram.XY.Current (localKL)

open Matrix Posterior.Precision

local instance : Nonempty (Spin 2) := ⟨exterior 0 0⟩

variable {P I J K L A B : Type} [Fintype P] [Fintype I] [Fintype J] [Fintype K]
  [Fintype L] [Fintype A] [Fintype B]

namespace White

variable (μ : Grid.Law) (S : Finset Site) {G : P → Observable}
    (hG : ∀ p, Measurable (G p)) {X : K → Observable} {Y : L → Observable}

omit [Fintype J] in
theorem continuous_project (U : Matrix K J ℝ) (hx : ∀ k, Continuous (X k)) (i : J) :
    Continuous (project U X i) := by
  change Continuous fun σ => ∑ k, U k i * X k σ
  exact continuous_finsetSum _ fun k _ => continuous_const.mul (hx k)

omit [Fintype J] in
private theorem project_integral (ρ : Measure (SpinConfiguration 2)) [IsFiniteMeasure ρ]
    (U : Matrix K J ℝ) (hx : ∀ k, Continuous (X k)) (i : J) :
    (∫ σ, project U X i σ ∂ρ) = (Uᵀ *ᵥ fun k => ∫ σ, X k σ ∂ρ) i := by
  change (∫ σ, ∑ k, U k i * X k σ ∂ρ) = ∑ k, U k i * (∫ σ, X k σ ∂ρ)
  rw [integral_finsetSum _ (fun k _ =>
    ((hx k).integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _)]
  simp only [integral_const_mul]

include hG in
omit [Fintype J] in
theorem shift_project (U : Matrix K J ℝ) (hx : ∀ k, Continuous (X k))
    (q : Precision.Sample (SpinConfiguration 2) P) (i : J) :
    shiftMean μ G (project U X i) q = (Uᵀ *ᵥ fun k => shiftMean μ G (X k) q) i := by
  let ρ := post μ G (Precision.report G q)
  have : IsProbabilityMeasure ρ := post_probability μ hG _
  change (∫ σ, project U X i σ ∂ρ) - (∫ σ, project U X i σ ∂μ.toMeasure) = _
  rw [project_integral ρ U hx, project_integral μ.toMeasure U hx, ← Pi.sub_apply, ← mulVec_sub]
  rfl

include hG in
theorem shift_add {x y : Observable} (hx : Continuous x) (hy : Continuous y)
    (q : Precision.Sample (SpinConfiguration 2) P) :
    shiftMean μ G (x+y) q = shiftMean μ G x q + shiftMean μ G y q := by
  let ρ := post μ G (Precision.report G q)
  have : IsProbabilityMeasure ρ := post_probability μ hG _
  have he (ν : Measure (SpinConfiguration 2)) [IsFiniteMeasure ν] :
      (∫ σ, (x+y) σ ∂ν) = (∫ σ, x σ ∂ν) + ∫ σ, y σ ∂ν :=
    integral_add (hx.integrable_of_hasCompactSupport (.of_compactSpace _))
      (hy.integrable_of_hasCompactSupport (.of_compactSpace _))
  change (∫ σ, (x+y) σ ∂ρ) - (∫ σ, (x+y) σ ∂μ.toMeasure) = _
  rw [he,he]
  exact add_sub_add_comm ..

include hG in
theorem gain_project [DecidableEq P] {M : Matrix P J ℝ} (hm : M*Mᵀ = 1)
    {x : Observable} (hx : Measurable x) :
    gain μ (read S) (project M G) x = gain μ (read S) G x := by
  exact integral_congr_ae (.of_forall fun _ => square_project hm _ hG hx _)

include hG in
theorem integrable_shift {x : Observable} (hx : Continuous x) :
    Integrable (fun q => shiftMean μ G x q ^ 2) (μ.toMeasure.prod (Heat.noise P)) := by
  obtain ⟨D,hd⟩ := compact_bound hx
  refine Integrable.of_bound
    (((measurable_mean μ hG hx.measurable).sub measurable_const).pow_const 2).aestronglyMeasurable
      ((D+D)^2) (.of_forall fun q => ?_)
  have hp := post_probability μ hG (Precision.report G q)
  rw [Real.norm_eq_abs,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _)
    ((abs_sub _ _).trans (add_le_add (abs_mean (post μ G (Precision.report G q)) hd)
      (abs_mean μ.toMeasure hd))) 2

include hG in
private theorem sum_price {R : J → Observable} (hR : ∀ i, Continuous (R i))
    (hX : ∀ i, Continuous (X i)) (hY : ∀ i, Continuous (Y i))
    (h : ∀ q, (∑ i, shiftMean μ G (R i) q ^ 2) =
      (∑ i, shiftMean μ G (X i) q ^ 2) - ∑ i, shiftMean μ G (Y i) q ^ 2) :
    ∑ i, price μ G (R i) = (∑ i, price μ G (X i)) - ∑ i, price μ G (Y i) := by
  have hs {D : Type} [Fintype D] {Z : D → Observable} (hz : ∀ i, Continuous (Z i)) :=
    integrable_finsetSum Finset.univ fun i _ => integrable_shift μ hG (hz i)

  unfold price
  rw [← integral_finsetSum _ fun i _ => integrable_shift μ hG (hR i),
    ← integral_finsetSum _ fun i _ => integrable_shift μ hG (hX i),
    ← integral_finsetSum _ fun i _ => integrable_shift μ hG (hY i),
    ← integral_sub (hs hX) (hs hY)]
  exact integral_congr_ae (.of_forall h)

include hG in
theorem sum_gain {R : J → Observable} (hR : ∀ i, Continuous (R i))
    (hX : ∀ i, Continuous (X i)) (hY : ∀ i, Continuous (Y i))
    (h : ∀ ν q, (∑ i, shiftMean ν G (R i) q ^ 2) =
      (∑ i, shiftMean ν G (X i) q ^ 2) - ∑ i, shiftMean ν G (Y i) q ^ 2) :
    ∑ i, gain μ (read S) G (R i) =
      (∑ i, gain μ (read S) G (X i)) - ∑ i, gain μ (read S) G (Y i) := by
  let κ := condDistrib id (read S) μ.toMeasure
  let ρ := μ.toMeasure.map (read S)
  have hs {D : Type} [Fintype D] {Z : D → Observable} (hz : ∀ i, Continuous (Z i)) :=
    integrable_finsetSum Finset.univ fun i _ => integrable_price ρ κ hG (hz i)

  unfold gain
  rw [← integral_finsetSum _ fun i _ => integrable_price ρ κ hG (hR i),
    ← integral_finsetSum _ fun i _ => integrable_price ρ κ hG (hX i),
    ← integral_finsetSum _ fun i _ => integrable_price ρ κ hG (hY i),
    ← integral_sub (hs hX) (hs hY)]
  exact integral_congr_ae (.of_forall fun e =>
    sum_price (prior κ e) hG hR hX hY (h _))

def joined (M : Matrix K J ℝ) (N : Matrix L J ℝ) (X : K → Observable)
    (Y : L → Observable) (i : J) : Observable :=
  project M X i + project N Y i

omit [Fintype J] in
theorem continuous_joined (M : Matrix K J ℝ) (N : Matrix L J ℝ)
    (hx : ∀ k, Continuous (X k)) (hy : ∀ l, Continuous (Y l)) (i : J) :
    Continuous (joined M N X Y i) :=
  (continuous_project M hx i).add (continuous_project N hy i)

include hG in
theorem loss_gain [DecidableEq K]
    (M : Matrix K (I ⊕ (A ⊕ B)) ℝ) (N : Matrix L (I ⊕ (A ⊕ B)) ℝ) (U : Matrix K I ℝ)
    (hM : M * Mᵀ = 1) (hu : ∀ k i, M k (.inl i) = U k i)
    (hMB : ∀ k b, M k (.inr (.inr b)) = 0)
    (hNA : ∀ l a, N l (.inr (.inl a)) = 0)
    (hx : ∀ k, Continuous (X k)) (hy : ∀ l, Continuous (Y l)) :
    ∑ a, gain μ (read S) G (joined M N X Y (.inr (.inl a))) =
      (∑ k, gain μ (read S) G (X k)) - ∑ i, gain μ (read S) G (project U X i) := by
  refine sum_gain μ S hG (fun a => continuous_joined M N hx hy (.inr (.inl a))) hx
    (continuous_project U hx) (fun ν q => ?_)
  simp only [joined,shift_add ν hG (continuous_project M hx _) (continuous_project N hy _),
    shift_project ν hG M hx,shift_project ν hG N hy,shift_project ν hG U hx]
  exact Merge.loss M N U hM hu hMB hNA
    (fun k => shiftMean ν G (X k) q) (fun l => shiftMean ν G (Y l) q)

end White

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse
end
