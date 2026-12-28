module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Signal.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Wall

/-!
# From invisible magnetic words to silent exterior walls

The report rows and the testing signs can both change at every mesh.
Bounded twist supplies the two annular changes of measure. The
noise comparison and vanishing of the signed packets apply before
the report accuracy is sent to its limit.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report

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

variable {V : PointSource n} {p : ℝ}

theorem simultaneous {d : ℝ}
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hf : ∀ x, |x| ≤ 1 → |φ x| ≤ 1)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hn : Tendsto n atTop atTop) (hi : V.Invisible ν (magneticTests z))
    (hv : 0 < v) (hc : 0 < C) (w : Screen ν A v V)
    {noise : ProbabilityMeasure ℝ} (hN : noise.toMeasure ≪ volume)
    (hd : 0 < d) (m : ℕ) :
    ∀ᶠ k in atTop, let s := size v (n k)
      ∀ a : Fin m → Site → SpinSpace 2, (∀ i x, ‖a i x‖ ≤ C / unit ν s) →
        ∀ q, Test q 1 → |pairing ν (V.X k) (φ ∘ average A s noise a q)| ≤ d := by
  let E := fun (k : ℕ) (a : Fin m → Site → SpinSpace 2) =>
    ∀ i x, ‖a i x‖ ≤ C / unit ν (size v (n k))
  let P := fun (k : ℕ) (a : Fin m → Site → SpinSpace 2) =>
    ∀ q, Test q 1 → |pairing ν (V.X k) (φ ∘ average A (size v (n k)) noise a q)| ≤ d
  have he (k : ℕ) : ∃ a, E k a ∧ (P k a → ∀ b, E k b → P k b) := by
    by_cases h : ∀ b, E k b → P k b
    · refine ⟨0, ?_, fun _ => h⟩
      intro i x
      simp only [Pi.zero_apply, norm_zero]
      exact div_nonneg hc.le (Real.sqrt_nonneg _)
    · push Not at h
      obtain ⟨b, hb, hh⟩ := h
      exact ⟨b, hb, fun h' => (hh h').elim⟩
  choose a ha hw using he
  have hp := w.pressure hν hS h hn hv hc ha
  have ht := table_continuous n A v a
  obtain ⟨_, hB, hb⟩ := hp.moment w.bounded ht
  have hresp := ((w.powers hν hS h hi hn hv hc ha).oscillatory hp w.bounded ht).smooth_comp_zero
    hφ hf w.bounded ht hB hb hN hd
  filter_upwards [hresp, w.agrees] with k hk hk'
  refine hw k fun q hq => ?_
  have hcont := hφ.comp ((continuous_smooth hN hq).comp (ht k))
  exact (congrArg abs (hk' _ (.of_continuous hcont)
    (table_support n A v a k (φ ∘ smooth noise q)))).symm.trans_le (hk q hq)

theorem quietReports (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hp : V.Degree p) (hi : V.Invisible ν (magneticTests z)) :
    QuietReports ν V := by
  intro A _ noise hN m C hC v hv d hd
  obtain ⟨w⟩ := exists_screen hν ht hn hp A hv
  exact simultaneous continuous_id (fun _ h => h) hν hS h hn hi hv hC w hN hd m

/-- Only the positive distance and the finite prediction degree matter
for the vacuum conclusion. -/
theorem silent_of_invisible (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hm : Matched ν) (hn : Tendsto n atTop atTop) (hp : V.Degree p)
    (hi : V.Invisible ν (magneticTests z)) : V.Silent ν :=
  (quietReports hν hS h ht hn hp hi).silent hν ht hm hn hp

theorem lowerVacuum (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (ht : Current.BoundedTwist) (hm : Matched ν) : LowerVacuum ν (magneticTests z) :=
  fun _ hn _ hp hi => silent_of_invisible hν hS h ht hm hn hp hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian MeasureTheory Filter Scaling Critical.Interaction Construction
open QFTInfra.Field.CorrelationFunction

/-- The remaining invisible cubic type is reduced to a degree-two
derivative classification and the power of the cut event estimate. -/
theorem closure_of_gradient {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {S : LatticeFamily} {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a : ℝ} {c : Part}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (ht : Current.BoundedTwist) (hm : Matched ν)
    (ha : 2 < a) (h4 : Fourth ν a) (hr : CubicReduction ν (magneticTests z) c) :
    ClosedAt ν (magneticTests z) c 3 := by
  obtain ⟨C, hC, hc⟩ := WallGate.cost_inner ht
  have hw := WallGate.wallComparison_of_cost hν
    ⟨C, hC, (eventually_ge_atTop 2).mono fun r he => hc r he⟩
  exact hr.closedAt hν hw h4 ha (Report.lowerVacuum hν hS h ht hm) (Shell.detects hν ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
