module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Local.Gain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.WeightedLocal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.WeightedMoment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.WeightedColor

/-! From a weighted plan to the local hypotheses used by the two mirror
estimates. The free-box absolute bound is deduced from the same sixth
moment as the bound on the quadratic correction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology
open Displacement
open StatisticalMechanics.PhaseDiagram (rotateConfig)


variable {P : Grid.Plan} {ν : Grid.Law} {X : Observable} {r : ℕ}
    {B B' L M a D K ℓ c : ℝ} {V : P.Ω → Weight P.I}

/-- Moment and symmetry data for a centered scalar reading. -/
structure Control (ν : Grid.Law) (r : ℕ) (X : Observable) (B : ℝ) : Prop where
  measurable : Measurable X
  dependsOn : DependsOn X (box r : Set Site)
  invariant : Invariant X
  centered : Local.Centered ν r X B
  moment : ∀ μ, Grid.Input ν r μ → MemLp X 6 μ.toMeasure ∧
    (eLpNorm X 6 μ.toMeasure).toReal ≤ B

theorem Control.reading (h : Control ν r X B) : Local.Reading ν r X B := by
  have hi := (h.moment ν (Or.inl rfl)).1
  refine ⟨⟨h.measurable, hi.mono_exponent (by norm_num), h.dependsOn⟩, h.invariant, ?_⟩
  intro s hs
  obtain ⟨hm, hb⟩ := h.moment (freeCube s) (Or.inr ⟨s, hs, rfl⟩)
  refine ⟨hm.integrable (by norm_num), le_trans ?_ hb⟩
  simp only [← Real.norm_eq_abs]
  rw [← lpNorm_one_eq_integral_norm hm.aestronglyMeasurable, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hm.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))

theorem Control.odd (h : Control ν r X B) (ho : ∀ σ, X (σ ∘ Neg.neg) = -X σ) :
    Local.Odd r X B :=
  ⟨ho, h.moment (freeCube (2*r)) (Or.inr ⟨2*r, by omega, rfl⟩)⟩

theorem Control.smul (h : Control ν r X B) (hc : 0 ≤ c) (hb : c * B ≤ B') :
    Control ν r (c • X) B' := by
  refine ⟨h.measurable.const_smul c, fun σ τ he => congrArg (c * ·) (h.dependsOn he),
    fun O σ τ hO => congrArg (c * ·) (h.invariant O σ τ hO), ?_, ?_⟩
  · change (∫ σ, c * X σ ∂ν.toMeasure) = 0
    rw [integral_const_mul, show (∫ σ, X σ ∂ν.toMeasure) = 0 from h.centered, mul_zero]
  · intro μ hμ
    obtain ⟨hi, he⟩ := h.moment μ hμ
    refine ⟨hi.const_smul c, ?_⟩
    change lpNorm (c • X) 6 μ.toMeasure ≤ _
    rw [lpNorm_const_smul, show (↑‖c‖₊ : ℝ) = ‖c‖ from rfl, Real.norm_eq_abs, abs_of_nonneg hc]
    exact (mul_le_mul_of_nonneg_left he hc).trans hb

theorem raw_control (hν : IsFreeBoundaryState betaChi ν)
    (hp : P.Valid ν M a B D r) (hc : ∀ t, Grid.ColorCovariant (P.data t))
    (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M) (hL : 0 ≤ L)
    (hw : ∀ t, Bounded (P.data t) M L (V t))
    (hm : ∀ n i b, Measurable fun t => V t n i b) (hK : 0 ≤ K) (hℓ : 0 < ℓ) :
    Control ν r (raw ν ℓ M K P.law P.data V)
      (K * ℓ⁻¹ ^ 3 * (L / 4096 * Grid.momentPrice a B D 6 * M ^ 24)) := by
  refine ⟨measurable_raw ν ℓ K P.law hp.measurable hm,
    raw_dependsOn hp.regular ℓ M K P.law V, ?_,
    integral_raw ℓ K P.law hp.measurable hp.regular ha hB hM hL hw hm, ?_⟩
  · intro O σ τ hτ
    rw [show τ = rotateConfig O σ from funext fun x => Subtype.ext (hτ x)]
    exact raw_rotate hν hc ℓ M K P.law V O σ
  · intro μ hμ
    simpa only [Nat.cast_ofNat] using
      raw_lp P.law hp.measurable hp.regular ha hB hM hL hw hm
        (p := 6) (by norm_num) hμ hp.channels hK hℓ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
