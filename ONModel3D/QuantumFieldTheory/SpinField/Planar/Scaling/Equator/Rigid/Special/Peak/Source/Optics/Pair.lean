module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Optics.Normalize
import Mathlib.Tactic.Ring

/-! Each transformed magnetic counterterm acquires the same
cubic factor as the scalar. The source and the magnetic point
supply complementary dimensions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Optics

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Mixed (Symbol Table)
open Stress.Fixed Critical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {t : ℕ → ℝ} {X : ℕ → Observable} {A : Table u ν t X}
    {d : ℝ} {g : Point 2 → Point 2} {k f j : Point 2 → ℝ}
    {x y : Point 2} {a b a' b' : Decay.Reading}

structure Matches (d : ℝ) (g : Point 2 → Point 2) (k : Point 2 → ℝ)
    (x : Point 2) (a b : Decay.Reading) : Prop where
  scalar : Related g k x a.scalar b.scalar
  spin : Related g k x a.spin b.spin
  coefficient : b.coefficient = k x ^ (-d) * a.coefficient

theorem Conformal.pair (h : Conformal A d g k f j) (hx : 0 < k x) (hy : 0 < k y)
    (hxy : x ≠ y) (ha : Matches d g k x a a') (hb : Matches d g k y b b') :
    Decay.pair A f x y a b = (k x)^3 * (k y)^3 * Decay.pair A j (g x) (g y) a' b' := by
  have he (v : ℝ) (hv : 0 < v) : v ^ Cloud.dimension d none = v^3 ∧
      v ^ Cloud.dimension d (some 0) = v^3 * v^(-d) := by
    rw [Cloud.dimension,Cloud.dimension,sub_eq_add_neg,rpow_add hv]
    norm_num
  obtain ⟨hx₁,hx₂⟩ := he _ hx
  obtain ⟨hy₁,hy₂⟩ := he _ hy
  rw [Decay.pair,Decay.pair,h.joint hx hy hxy ha.scalar hb.scalar,
    h.joint hx hy hxy ha.scalar hb.spin,h.joint hx hy hxy ha.spin hb.scalar,
    h.joint hx hy hxy ha.spin hb.spin,hx₁,hx₂,hy₁,hy₂,ha.coefficient,hb.coefficient]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Optics
end
