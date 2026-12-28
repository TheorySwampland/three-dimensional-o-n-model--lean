module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Displacement
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.PointVector

/-! A point reading from the heated limit. At each fixed nonzero
displacement the lattice value is Cauchy by comparison to one pair of
fixed smearing functions, whose radius depends only on the error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open scoped Topology

open QFTInfra.Foundation
open Stress (position)
open FirstZero.Ball (RealWord)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2}
variable {a : ℕ → Spacing} {β : ℕ → ℝ} {x : ℕ → Site} {X : Point 2}

/-- The full dot product has two equal component contributions.
The limit is determined entirely by the continuum law. -/
def kernel (P : FieldLaw 2) (X : Point 2) : ℝ :=
  2 * limUnder atTop (fun j => RealWord P (fun _ : Fin 2 => 0) (Rotation.probes ![0, X] j))

private theorem near_difference {a : Spacing} (v : Fin 2 → Site)
    {δ : ℝ} (h : ∀ i, dist (position a (v i)) (![0, X] i) ≤ δ / 2) :
    dist (position a (v 1 - v 0)) X ≤ δ := by
  have h₁ : dist (position a (v 1)) X ≤ δ / 2 := h 1
  have h₀ : dist (position a (v 0)) 0 ≤ δ / 2 := h 0
  have he : position a (v 1 - v 0) = position a (v 1) - position a (v 0) := by
    funext i
    simp [position, mul_sub]
  rw [he]
  refine (dist_triangle _ (position a (v 1)) _).trans ?_
  rw [dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg, ← dist_zero_right]
  exact (add_le_add h₀ h₁).trans_eq (add_halves δ)

private theorem close (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : Vanishing a) (hb : ∀ᶠ i in atTop, β i ∈ Set.Ioc 0 betaChi)
    (h : HasFieldLimit atTop (fun i => law (XY.freeState (β i)) S (probeUnit ν S p) (a i)) P)
    (hX : X ≠ 0) (hx : Tendsto (fun i => position (a i) (x i)) atTop (𝓝 X))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ f : Fin 2 → RealTest, (∀ i, IsUnitBumpAt (f i) (![0, X] i) δ) →
      ∀ᶠ i in atTop, dist ((probeUnit ν S p (a i)).val ^ 2 *
        spinTwoPoint (XY.freeState (β i)) (x i) / 2) (RealWord P (fun _ => 0) f) < ε := by
  obtain ⟨δ, hδ, hc⟩ := near hν hS hp ha hb hX hx hε
  refine ⟨δ / 2, half_pos hδ, fun f hf => Equator.Magnetic.close_window
    (ρ := fun i => XY.freeState (β i)) hS ha h (fun _ => 0) hf hε _ ?_⟩
  filter_upwards [hc, hb] with i hi hi' v hv
  have hr := free_regular hi'
  have he : spinMoment (XY.freeState (β i)) (fun _ : Fin 2 => 0) v =
      spinTwoPoint (XY.freeState (β i)) (v 1 - v 0) / 2 := by
    simp only [spinMoment, Fin.prod_univ_two, hr.symmetric.coordinate_pair hr.reflection.stationary]
    norm_num
  erw [he, ← mul_div_assoc, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right (hi _ (near_difference v hv)) zero_le_two

/-- Uniformly close lattice representatives give the same value, even
when the underlying spin law varies with the mesh. -/
theorem tendsto_kernel (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : Vanishing a) (hb : ∀ᶠ i in atTop, β i ∈ Set.Ioc 0 betaChi)
    (h : HasFieldLimit atTop (fun i => law (XY.freeState (β i)) S (probeUnit ν S p) (a i)) P)
    (hX : X ≠ 0) (hx : Tendsto (fun i => position (a i) (x i)) atTop (𝓝 X)) :
    Tendsto (fun i => (probeUnit ν S p (a i)).val ^ 2 * spinTwoPoint (XY.freeState (β i)) (x i))
      atTop (𝓝 (kernel P X)) := by
  let f (i : ℕ) := (probeUnit ν S p (a i)).val ^ 2 * spinTwoPoint (XY.freeState (β i)) (x i) / 2
  let g (j : ℕ) := RealWord P (fun _ : Fin 2 => 0) (Rotation.probes ![0, X] j)
  have he {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ᶠ i in atTop, dist (f i) (g j) < ε := by
    obtain ⟨δ, hδ, hc⟩ := close hν hS hp ha hb h hX hx hε
    filter_upwards [Rotation.radius_tendsto.eventually_le_const hδ] with j hj
    exact hc _ fun k => (Rotation.probes_bump ![0, X] j k).mono hj
  have hf : CauchySeq f := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨j, hj⟩ := (he (half_pos hε)).exists
    obtain ⟨N, hN⟩ := eventually_atTop.mp hj
    refine ⟨N, fun m hm n hn => ?_⟩
    exact (dist_triangle_right _ _ (g j)).trans_lt
      ((add_lt_add (hN m hm) (hN n hn)).trans_eq (add_halves ε))
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hf
  have hg : Tendsto g atTop (𝓝 w) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [he (half_pos hε)] with j hj
    obtain ⟨i, hi, hi'⟩ := (hj.and (Metric.tendsto_nhds.mp hw _ (half_pos hε))).exists
    rw [dist_comm] at hi
    exact (dist_triangle _ (f i) _).trans_lt ((add_lt_add hi hi').trans_eq (add_halves ε))
  change Tendsto _ atTop (𝓝 (2 * limUnder atTop g))
  rw [hg.limUnder_eq]
  exact (hw.const_mul 2).congr fun i => mul_div_cancel₀ _ two_ne_zero

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
