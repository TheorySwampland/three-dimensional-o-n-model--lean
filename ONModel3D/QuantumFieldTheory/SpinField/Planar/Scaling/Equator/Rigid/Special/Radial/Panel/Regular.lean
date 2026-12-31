module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel.Continuity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder.Regular
import Mathlib.Tactic.Linarith

/-! Regularity on both portions of any admissible cylinder,
including the outer annulus, with no positivity assumption on
the intervening operator. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel

open QFTInfra.Foundation NonGaussian Critical MeasureTheory Filter
open Equator.Loop.Time.Light.Plane (origin Hilbert nested_le)
open Axis.Purity.Insert (Grid Column)
open Cylinder (point Regular continuous_point)
open scoped Topology InnerProductSpace ComplexConjugate

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {u : Ultrafilter ℕ} {t : ℕ → ℝ} {g : Grid hν u t}
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (K : Column g) {V : Point 2 → Point 2} {s b r : ℝ}

local notation "Ω" => origin hν (nested_le u hW) g.tends
local notation "H" => Hilbert hν (nested_le u hW) g.tends

private theorem entries (hV : Continuous V) (w x : H) {f a b : ℝ → ℝ}
    (hf : Continuous f) (ha : Continuous a) (hb : Continuous b)
    (h : ∀ τ : ℝ, 0 < τ → τ ≤ 9*r/8 → 0 < a τ ∧ 0 < b τ) :
    Cylinder.Regular s r (fun τ z i => ∑ j : Fin 3, V (point (f τ) z) j •
      conj (Opening.element hW K i j (point (f τ) z) (a τ) (b τ) w x)) := by
  intro τ hτ hτ' z _ i
  obtain ⟨h₁,h₂⟩ := h τ hτ hτ'
  refine tendsto_finsetSum _ fun j _ => ?_
  have hv := ((continuous_apply j).comp (hV.comp (continuous_point hf))).continuousAt
    (x := (τ,z))
  exact hv.smul (Complex.continuous_conj.continuousAt.comp
    (continuous_element hW K w x i j f a b ha hb h₁ h₂ z))

theorem regular (hV : Continuous V) (hs : 0 < s) (he : s = 3*b)
    (_hr : 0 < r) (hr' : r ≤ s/50) (x w : H) (A : H →L[ℂ] H) :
    Cylinder.Regular s r (below hW K V s b x A) ∧ Cylinder.Regular s r (above hW K V s b w A) := by
  constructor
  · refine entries hW K hV (A Ω) x (f := fun t => s-t) (a := id) (b := fun t => s-t-b)
      (continuous_const.sub continuous_id) continuous_id
      ((continuous_const.sub continuous_id).sub continuous_const) ?_
    exact fun τ ht ht' => ⟨ht,by linarith only [hs,he,hr',ht']⟩
  refine entries hW K hV Ω (A.adjoint w) (f := fun t => s+t) (a := fun _ => b) (b := id)
    (continuous_const.add continuous_id) continuous_const continuous_id ?_
  exact fun τ ht _ => ⟨by linarith only [hs,he],ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel
end
