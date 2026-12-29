module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Pair.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Cluster

/-! A positive magnetic unit leaves the probe variance positive on the
same mesh subsequence. At every radius the annular conditional expectation
therefore preserves the inner reading against all exterior tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus

open Critical NonGaussian MeasureTheory Filter
open QFTInfra.Foundation hiding radius
open Recovery.Strong.Magnetic (info info_le)
open Critical.Interaction (radius)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {x : Point 2} {r : ℝ}

private theorem rescaled_limit (hS : IsRawField S) (hQ : Q ∈ clusterLaws ν S p) (c : Spacing) :
    ∃ (a : ℕ → Spacing) (z : Spacing → Spacing), Vanishing a ∧
      Tendsto (fun i => law ν S z (a i)) atTop (𝓝 (Q.map (fun ω => c.val • ω))) := by
  obtain ⟨a,ha,hl⟩ := hQ
  let z := probeUnit ν S p
  let w := fun b => (⟨c.val * (z b).val,mul_pos c.property (z b).property⟩ : Spacing)
  refine ⟨a,w,ha,(tendsto_map_smul hl (tendsto_const_nhds (x := c.val))).congr fun i => ?_⟩
  rw [law_change ν hS z w (a i)]
  simp only [w,mul_div_cancel_right₀ _ (z (a i)).property.ne']
  rfl

theorem separates (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (c : Spacing) (x : Point 2) (hr : 0 < r) :
    Recovery.Separation.Conditional (Q.map (fun ω => c.val • ω))
      (within x r) (beyond x r) (band x r) := by
  obtain ⟨a,z,ha,hl⟩ := rescaled_limit hS hQ c
  have hn : (Q.map (fun ω => c.val • ω)).toMeasure ≠ Measure.dirac (0 : Field 2) := by
    have he := second_map_smul Q c.val (componentTest 0 p)
    rw [(cluster_unit hν hS hp hQ).2,mul_one] at he
    intro h
    rw [h,integral_dirac] at he
    have hc := sq_pos_of_pos c.property
    exact hc.ne (by simpa using he)
  have h := Stress.Geometry.continuous_radius.comp
    (continuous_id.sub (continuous_const (y := x)))
  refine Recovery.Separation.of_closed hν hS ha hl hn
    (isClosed_le h continuous_const) (isClosed_le continuous_const h) ?_ ?_ (Set.Subset.refl _)
    (Set.Subset.refl _)
  · exact Set.disjoint_left.mpr fun y hy hz =>
      (not_le.mpr (half_lt_self hr)) (le_trans hz hy)
  ext y
  change ¬ (r/2 < radius (y-x) ∧ radius (y-x) < r) ↔
    radius (y-x) ≤ r/2 ∨ r ≤ radius (y-x)
  simp only [not_and_or,not_lt]

variable {μ : FieldLaw 2} {X Y : Field 2 → ℝ}

theorem pair_ae (h : Recovery.Separation.Conditional μ (within x r) (beyond x r) (band x r))
    (hx : AEStronglyMeasurable[info (within x r)] X μ.toMeasure)
    (hy : AEStronglyMeasurable[info (beyond x r)] Y μ.toMeasure)
    (hX : MemLp X 2 μ.toMeasure) (hY : MemLp Y 2 μ.toMeasure) :
    (∫ ω, μ.toMeasure[X|info (band x r)] ω * Y ω ∂μ.toMeasure) =
      ∫ ω, X ω * Y ω ∂μ.toMeasure := by
  have hm := h.pairing (X := hX.toLp X) (v := hY.toLp Y)
    (hx.congr hX.coeFn_toLp.symm) (hy.congr hY.coeFn_toLp.symm)
  have he := hX.condExpL2_ae_eq_condExp (𝕜 := ℝ) (info_le (band x r))
  rw [L2.inner_def,L2.inner_def] at hm
  simp only [Real.inner_apply] at hm
  refine (integral_congr_ae ?_).trans (hm.trans (integral_congr_ae ?_))
  · filter_upwards [he,hY.coeFn_toLp] with ω h₁ h₂
    rw [h₁,h₂,mul_comm]
  filter_upwards [hX.coeFn_toLp,hY.coeFn_toLp] with ω h₁ h₂
  rw [h₁,h₂,mul_comm]

theorem pair (h : Recovery.Separation.Conditional μ (within x r) (beyond x r) (band x r))
    (hx : Measurable[info (within x r)] X) (hy : Measurable[info (beyond x r)] Y)
    (hX : MemLp X 2 μ.toMeasure) (hY : MemLp Y 2 μ.toMeasure) :
    (∫ ω, μ.toMeasure[X|info (band x r)] ω * Y ω ∂μ.toMeasure) =
      ∫ ω, X ω * Y ω ∂μ.toMeasure :=
  pair_ae h hx.aestronglyMeasurable hy.aestronglyMeasurable hX hY

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus
end
