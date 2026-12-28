module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Low.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Low.Single

/-!
# The single-box route to the lower vacuum

First choose a truncation using the power saving. For this fixed
truncation the single-box approximation uses a fixed number of noisy
rows. Their continuous sign then has a vanishing magnetic pairing.
This argument uses only one exterior approximation at a time.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Low

open Critical NonGaussian MeasureTheory Filter Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology InnerProductSpace

variable {ν q : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C D v : ℝ}
    {n : ℕ → ℕ} {m A r : ℕ} {X H : Observable}

open Report
open Construction.Displacement.Report (Window wall SingleBox)
open scoped Topology

variable {s : ℕ} {u d p a : ℝ} {V : PointSource n}
    {noise : ProbabilityMeasure ℝ} {w : (Fin m → ℝ) → ℝ}

theorem vacuum_zero (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hs : SingleBox ν) (hc : TailControl ν a) (ha : 0 < a) (hp : p < a)
    (hn : Tendsto n atTop atTop) (hV : V.Degree p) (hi : V.Invisible ν (magneticTests z))
    (hu : 0 < u) :
    Tendsto (fun k => vacuum ν (V.X k) ⌊u * n k⌋₊) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let e := ε / 8
  have he : 0 < e := by unfold e; positivity
  have hv := half_pos hu
  obtain ⟨B, hB, htr⟩ := hc.truncation hν hn ha hp hV hv he
  let d := e / B
  have hd : 0 < d := div_pos he hB
  obtain ⟨m, C, noise, hC, hN, hsingle⟩ := hs d hd
  have hz := exterior_zero (continuous_sign hd) (fun x _ => sign_le hd x)
    hν hS h ht hn hV hi hv hC hN he m
  have hg := fraction_grows hn hv
  filter_upwards [htr, hz, hg.eventually hsingle, hg.eventually (eventually_gt_atTop 0),
    V.support_fraction hv, V.support_fraction hu] with k h₁ h₂ h₃ hr hk hk'
  have hle : 2 * ⌊u / 2 * n k⌋₊ ≤ ⌊u * n k⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_mul, Nat.cast_ofNat]
    linarith only [Nat.floor_le (by positivity : 0 ≤ u / 2 * n k)]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (vacuum_nonneg ..)]
  refine (vacuum_mono hν (by omega) hle (V.bounded k) (dependsOn_box_mono hk'
    (V.support k))).trans_lt ((single_estimate hν hr (V.bounded k)
      (dependsOn_box_mono hk (V.support k)) hB h₁ hd hN h₃ h₂).trans_lt ?_)
  rw [mul_left_comm B 3, show B * d = e from mul_div_cancel₀ _ hB.ne']
  unfold e
  linarith

theorem lowerVacuum (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hs : SingleBox ν) (hc : TailControl ν a) (ha : 2 < a) :
    LowerVacuum ν (magneticTests z) := by
  intro n hn V hV hi
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact vacuum_zero hν hS h ht hs hc (by linarith) ha hn hV hi hu

theorem closure_of_gradient {c : Part} {b : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hs : SingleBox ν) (hc : TailControl ν a) (ha : 2 < a)
    (h4 : Fourth ν b) (hb : 2 < b) (hr : CubicReduction ν (magneticTests z) c) :
    ClosedAt ν (magneticTests z) c 3 := by
  obtain ⟨C, hC, hh⟩ := WallGate.cost_inner ht
  have hw := WallGate.wallComparison_of_cost hν
    ⟨C, hC, (eventually_ge_atTop 2).mono fun r he => hh r he⟩
  exact hr.closedAt hν hw h4 hb (lowerVacuum hν hS h ht hs hc ha) (Shell.detects hν ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Low
end
