module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Curl
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Small compact probes and a three-window test suitable for transposing
a curl onto the stress kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open OrderedPhase.Wick (axisDerivative)
open StatisticalMechanics.Stiffness.Joint (axisDerivative_comm compact_axisDerivative
  tsupport_axisDerivative_subset)
open scoped Topology ContDiff

/-- A positive bump with prescribed center and arbitrarily small support. -/
structure Probe (x : Point 2) (r : ℝ) (f : RealTest) : Prop where
  compact : HasCompactSupport ⇑f
  nonneg : ∀ y, 0 ≤ f y
  center : f x ≠ 0
  support : ∀ y ∈ tsupport ⇑f, dist y x < r

theorem exists_probe (x : Point 2) {r : ℝ} (hr : 0 < r) :
    ∃ f : RealTest, Probe x r f := by
  let b : ContDiffBump x := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let f : RealTest := b.hasCompactSupport.toSchwartzMap b.contDiff
  refine ⟨f, b.hasCompactSupport, fun y => b.nonneg, ?_, ?_⟩
  · exact (b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)).trans_ne
      one_ne_zero
  · intro y hy
    change y ∈ tsupport b at hy
    rw [b.tsupport_eq, Metric.mem_closedBall] at hy
    exact hy.trans_lt (half_lt_self hr)

/-- The differentiated first factor is the stream function. -/
def packet (ψ f g : RealTest) (p : Triple) := ψ p.1 * (f (p.2 0) * g (p.2 1))

theorem packet_smooth (ψ f g : RealTest) : ContDiff ℝ ∞ (packet ψ f g) :=
  ((ψ.smooth _).comp contDiff_fst).mul
    (((f.smooth _).comp ((contDiff_apply ℝ _ 0).comp contDiff_snd)).mul
      ((g.smooth _).comp ((contDiff_apply ℝ _ 1).comp contDiff_snd)))

theorem packet_support {ψ f g : RealTest} {p : Triple} (hp : p ∈ tsupport (packet ψ f g)) :
    p.1 ∈ tsupport ⇑ψ ∧ p.2 0 ∈ tsupport ⇑f ∧ p.2 1 ∈ tsupport ⇑g := by
  let E := {p : Triple | p.1 ∈ tsupport ⇑ψ ∧ p.2 0 ∈ tsupport ⇑f ∧ p.2 1 ∈ tsupport ⇑g}
  have hE : IsClosed E :=
    ((isClosed_tsupport _).preimage continuous_fst).inter
      (((isClosed_tsupport _).preimage ((continuous_apply 0).comp continuous_snd)).inter
        ((isClosed_tsupport _).preimage ((continuous_apply 1).comp continuous_snd)))
  refine closure_minimal ?_ hE hp
  intro y hy
  change ψ y.1 * (f (y.2 0) * g (y.2 1)) ≠ 0 at hy
  exact ⟨subset_tsupport _ (left_ne_zero_of_mul hy),
    subset_tsupport _ (left_ne_zero_of_mul (right_ne_zero_of_mul hy)),
    subset_tsupport _ (right_ne_zero_of_mul (right_ne_zero_of_mul hy))⟩

theorem packet_compact {ψ f g : RealTest} (hc : HasCompactSupport ⇑ψ)
    (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g) :
    HasCompactSupport (packet ψ f g) := by
  let A : Fin 2 → Set (Point 2) := ![tsupport ⇑f, tsupport ⇑g]
  have ha : ∀ i, IsCompact (A i) := by
    intro i
    fin_cases i
    · exact hf
    · exact hg
  refine (IsCompact.prod hc (isCompact_pi_infinite ha)).of_isClosed_subset
    (isClosed_tsupport _) ?_
  intro y hy
  obtain ⟨h, h₁, h₂⟩ := packet_support hy
  refine ⟨h, ?_⟩
  intro i
  fin_cases i
  · exact h₁
  · exact h₂

theorem packet_centerDerivative (i : Fin 3) (ψ f g : RealTest) :
    centerDerivative i (packet ψ f g) = packet (axisDerivative i ψ) f g := by
  funext p
  let B : Config 2 2 → ℝ := fun q => f (q 0) * g (q 1)
  have hB : DifferentiableAt ℝ B p.2 :=
    (f.differentiableAt.comp p.2 (hasFDerivAt_apply _ _).differentiableAt).mul
      (g.differentiableAt.comp p.2 (hasFDerivAt_apply _ _).differentiableAt)
  have h := (ψ.differentiableAt.hasFDerivAt.comp p hasFDerivAt_fst).fun_mul
    (hB.hasFDerivAt.comp p hasFDerivAt_snd)
  change fderiv ℝ (fun q : Triple => (⇑ψ ∘ Prod.fst) q * (B ∘ Prod.snd) q) p (move i) =
    fderiv ℝ ψ p.1 (Pi.single i 1) * B p.2
  rw [h.fderiv]
  simp [move, mul_comm]

theorem packet_positive_center {x y z : Point 2} {r : ℝ} {ψ f g : RealTest}
    (hψ : Probe z r ψ) (hf : Probe x r f) (hg : Probe y r g) :
    packet ψ f g (z, ![x, y]) ≠ 0 :=
  mul_ne_zero hψ.center (mul_ne_zero hf.center hg.center)

theorem packet_nonneg {x y z : Point 2} {r : ℝ} {ψ f g : RealTest}
    (hψ : Probe z r ψ) (hf : Probe x r f) (hg : Probe y r g) (p : Triple) :
    0 ≤ packet ψ f g p :=
  mul_nonneg (hψ.nonneg _) (mul_nonneg (hf.nonneg _) (hg.nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response
end
