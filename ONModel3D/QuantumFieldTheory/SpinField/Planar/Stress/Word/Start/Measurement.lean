module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Start.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Expansion.Pair

/-!
# The antipodal measurement at an integer ratio

Fix m and let the stencil width R grow. The stencil was formed at 1/R.
The magnetic point limits are applied at 1/(mR), so the ratio of magnetic
normalizations occurs twice.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

namespace Start

/-- Exact equality on the lattice. No positivity of the two-point denominator
at an individual mesh is needed. -/
theorem measurement (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (m R : ℕ+) (c : Part) :
    let t := inverseWidth m
    let a := ratioMesh t R
    let x := (m.val * R.val) • ray c
    antipodal ν Δ c (template Δ B z R (polarization c)) (m.val * R.val) =
      -probePrefactor Δ c * ((t.val ^ (-2 * Δ) *
        ((z (inverseWidth R)).val / (z a).val) ^ 2 * splitReading ν Δ B z m c R) /
        ((z a).val ^ 2 * ∫ σ, (σ x).val 0 * (σ (-x)).val 0 ∂ν.toMeasure)) := by
  let t := inverseWidth m
  let a := ratioMesh t R
  have hz : (z a).val ^ 2 ≠ 0 := pow_ne_zero _ (z a).property.ne'
  have ha : a.val⁻¹ = ((m.val * R.val : ℕ) : ℝ) := by
    unfold a t
    rw [mesh_product]
    simp [inverseWidth]
  have he := Expansion.template_pair ν Δ B z t R c ((m.val * R.val) • ray c)
  dsimp only at he ⊢
  have rearrange (P M u v q : ℝ) (hq : q ≠ 0) :
      P * M ^ 3 * u / v = -P * ((-M ^ 3) * q * u / (q * v)) := by
    rw [mul_comm (-M ^ 3) q, mul_assoc q, mul_div_mul_left _ _ hq]
    ring
  rw [splitReading, ← he, ha]
  exact rearrange (probePrefactor Δ c) _ _ _ _ hz

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)} {Δ B : ℝ}

/-- The inner limit is a split continuum tensor with an exterior pair at ±v. -/
theorem measurement_limit (h₂ : HasSpinKernelLimit ν z K 2)
    (h₄ : HasSpinKernelLimit ν z K 4)
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = K 4 l x)
    (hK : UnitTwoPoint K Δ) (B : ℝ) (m : ℕ+) (c : Part)
    (hs : Real.sqrt 2 * (inverseWidth m).val < radius (rayPoint c))
    (hz : Tendsto (fun R : ℕ+ =>
      let t := inverseWidth m
      t.val ^ (-2 * Δ) * ((z (inverseWidth R)).val / (z (ratioMesh t R)).val) ^ 2)
      atTop (𝓝 1)) :
    Tendsto (fun R : ℕ+ =>
      antipodal ν Δ c (template Δ B z R (polarization c)) (m.val * R.val))
      atTop (𝓝 (response G K Δ B c (Real.sqrt 2 * (inverseWidth m).val))) := by
  have hp := unitTwoPoint_antipodal_pos (rayPoint_ne_zero c) hK 0
  have hu := hz.mul (splitReading_limit h₄ hm Δ B m c hs)
  rw [one_mul] at hu
  exact ((hu.div (pair_limit h₂ m c) hp.ne').const_mul (-probePrefactor Δ c)).congr
    fun R => (measurement ν Δ B z m R c).symm

/-- First let the stencil radius grow at fixed scale ratio. The second limit
then removes the physical splitting. The threshold for R can depend on m. -/
theorem measurement_start_of_response (h₂ : HasSpinKernelLimit ν z K 2)
    (h₄ : HasSpinKernelLimit ν z K 4)
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = K 4 l x)
    (hK : UnitTwoPoint K Δ)
    (hz : ∀ t : Spacing, Tendsto (fun R : ℕ+ =>
      t.val ^ (-2 * Δ) * ((z (inverseWidth R)).val / (z (ratioMesh t R)).val) ^ 2)
      atTop (𝓝 1))
    (c : Part) (hr : Tendsto (response G K Δ B c) (𝓝[>] 0) (𝓝 1)) (d : ℝ) (hd' : 0 < d) :
    ∀ᶠ m : ℕ+ in atTop, ∀ᶠ R : ℕ+ in atTop,
      |antipodal ν Δ c (template Δ B z R (polarization c)) (m.val * R.val) - 1| ≤ d := by
  have hsmall := (tendsto_nhdsWithin_iff.mp width_limit).1.eventually_lt_const
    (Geometry.radius_pos (rayPoint_ne_zero c))
  have hresp := hr.comp width_limit
  filter_upwards [hsmall, Metric.tendsto_nhds.mp hresp _ (half_pos hd')] with m hm' hclose
  have hinner := measurement_limit h₂ h₄ hm hK B m c hm' (hz (inverseWidth m))
  filter_upwards [Metric.tendsto_nhds.mp hinner _ (half_pos hd')] with R hR
  rw [← Real.dist_eq]
  exact ((dist_triangle _ (response G K Δ B c (Real.sqrt 2 * (inverseWidth m).val)) _).trans_lt
    ((add_lt_add hR hclose).trans_eq (add_halves d))).le
/-- The continuum point splitting and the Ward normalization imply the
response hypothesis used in the two sequential measurements. -/
theorem measurement_start (h₂ : HasSpinKernelLimit ν z K 2)
    (h₄ : HasSpinKernelLimit ν z K 4)
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = K 4 l x)
    (hs : HasPointSplitting G Δ B) (ht : HasStressThreePoint G Δ)
    (hK : UnitTwoPoint K Δ) (hd : 0 < Δ)
    (hz : ∀ t : Spacing, Tendsto (fun R : ℕ+ =>
      t.val ^ (-2 * Δ) * ((z (inverseWidth R)).val / (z (ratioMesh t R)).val) ^ 2)
      atTop (𝓝 1))
    (c : Part) (d : ℝ) (hd' : 0 < d) :
    ∀ᶠ m : ℕ+ in atTop, ∀ᶠ R : ℕ+ in atTop,
      |antipodal ν Δ c (template Δ B z R (polarization c)) (m.val * R.val) - 1| ≤ d :=
  measurement_start_of_response h₂ h₄ hm hK hz c (response_limit hs ht hK hd c) d hd'

end Start

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
