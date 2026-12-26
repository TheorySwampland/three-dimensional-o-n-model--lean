module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise.Kernel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise.Positive
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise.Rule
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise.Read
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Covariance
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Positive
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Strong
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Motion
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Scale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Derivative
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Permutation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Charge

/-! From separated point-split limits to the field in the reflection
space. The covariance coefficient is recovered from one positive word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion

open Filter QFTInfra.Foundation Scaling NonGaussian
open Scaling.Collision (State UnitFn)

/-- These are conditions on the magnetic point readings themselves,
before changing to the mixed kernel in the target statement. -/
structure Construction (A : Basic.Spin) (α : ℝ) (K : Kernel) : Prop where
  limit : Basic.PairLimit A α K
  lower : Basic.Nonvanishing A α
  analytic : ∀ w : Word, w.Separated →
    AnalyticAt ℝ (fun u : Config 2 w.n × Config 2 w.m =>
      K ⟨w.n, w.m, w.p, w.q, u.1, u.2⟩) (w.x, w.y)
  derivatives : ∀ (n m : ℕ) (p : Fin n → Sign) (q : Fin m → Sign)
      (D : Set (Config 2 n × Config 2 m)), IsCompact D →
      let word := fun u : Config 2 n × Config 2 m => Word.mk n m p q u.1 u.2
      (∀ u ∈ D, (word u).Separated) → ∀ k : ℕ,
        TendstoUniformlyOn
          (fun h : Config 2 m => iteratedFDeriv ℝ k (fun u => Basic.read A α (word u) h))
          (iteratedFDeriv ℝ k (K ∘ word)) (shrinking m) D

theorem Construction.isFusion {ν : State} {S : LatticeFamily} {z : UnitFn}
    {μ : FieldLaw 2} {Δ α : ℝ} {K : Kernel}
    (hc : Construction (Pointwise.spin ν z) α K) (h : Magnetic ν S z μ Δ) :
    ∃ c : ℝ, 0 < c ∧ IsFusion μ Δ α c K := by
  have hl := hc.limit
  have hs := Pointwise.rule h
  have hp := Basic.positive hl (Pointwise.positive h)
  have hg := Basic.strong hl hc.lower
  obtain ⟨c, hp', he⟩ := Basic.covariance hl hs hp hg
  exact ⟨c, hp', Pointwise.reads h hl, hc.analytic, Basic.neutral hl hs, Basic.permutation hl,
    Basic.conjugate hl hs, Basic.euclidean hl hs, Basic.scaling hl hs, he,
    Basic.smooth hl hc.derivatives, hp, hg⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion
end
