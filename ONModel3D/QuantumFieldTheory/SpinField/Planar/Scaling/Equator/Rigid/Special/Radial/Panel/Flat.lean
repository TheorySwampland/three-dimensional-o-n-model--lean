module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Vertical.Interval
import Mathlib.Tactic.Linarith

/-! The exterior and the two intermediate strips all have zero
flux against a test supported in their respective open regions. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Vertical

open Filter NonGaussian Critical
open QFTInfra.Foundation
open MeasureTheory (ProbabilityMeasure)
open Equator.Loop.Time.Light.Plane (Hilbert nested_le)
open Axis.Purity.Insert (Grid Column)
open Selection.Network.Mobius (Table)
open Selection.Network.Eliminate.Origin.Cap.Traction (Dual)
open Planar.Stress.WardFlux.Single (Killing)
open Cylinder (Flat outside upper lower)
open scoped Topology ContDiff

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {t : ℕ → ℝ} {g : Grid hν U t}
    {W : Ultrafilter (ℕ × ℕ)} {hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop}
    {b r c s d : ℝ} {Λ : Table →ₗ[ℝ] ℝ}
    {x w z u : Hilbert hν (nested_le U hW) g.tends}
    {K : Column g} {V : Point 2 → Point 2}

private theorem flat {a : Point 2} {O : Set (Point 2)}
    (h : Dual.View hν g.F g.p K.system K.tensor K.table K.step K.M K.δ b r a Λ)
    (hV : ContDiff ℝ ∞ V) (hk : Killing V) (hf : ∀ y ∈ O, Dual.Free b r a y) :
    Flat (tensor K Λ) V O :=
  ⟨fun y hy => h.tensor_continuousAt (hf y hy),
    fun hψ hc hs => h.charge_zero hV hk hψ hc fun y hy => hf y (hs y hy)⟩

namespace Session

variable (h : Session K hW s c b r Λ w x z u)
    (hV : ContDiff ℝ ∞ V) (hk : Killing V)
include h hV hk

theorem exterior : Flat (tensor K Λ) V (outside s (10*b) (10*r)) :=
  flat h.view hV hk fun _ hy => hy

theorem top (hd : 0 < d) (hd' : d ≤ s/50) : Flat (tensor K Λ) V (upper s d) := by
  refine flat (h.window hd hd' (L := s+d/2) (B := s+2*d) (.inr ⟨rfl,rfl⟩)) hV hk ?_
  intro y hy
  obtain ⟨h₁,h₂⟩ := hy
  exact Window.free (by linarith) (by linarith)

theorem bottom (hd : 0 < d) (hd' : d ≤ s/50) : Flat (tensor K Λ) V (lower s d) := by
  refine flat (h.window hd hd' (L := s-2*d) (B := s-d/2) (.inl ⟨rfl,rfl⟩)) hV hk ?_
  intro y hy
  obtain ⟨h₁,h₂⟩ := hy
  exact Window.free (by linarith) (by linarith)

end Session

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Vertical
end
