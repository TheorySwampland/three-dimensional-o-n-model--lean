module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Support.Pass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Tower.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Depth
import Mathlib.Tactic.Positivity

/-! Package the graph spaces at one width and their singleton units.
The weight center can range over all of space or an empty set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Reference Reference.Boundary Reference.Locality
open Filter Finset Real
open scoped Topology Classical

open Atlas
open QFTInfra.Foundation (Point)

namespace Tower

variable {n b m : ℕ} {W E Z : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k K M D C c κ μ a τ γ σ : ℝ}

structure Sheet (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] (k : ℝ) (n : ℕ) where
  c : Canvas (Cell n)
  G : Finset (Cell n) → Type
  [norm : ∀ s, NormedAddCommGroup (G s)]
  [space : ∀ s, NormedSpace ℝ (G s)]
  [complete : ∀ s, CompleteSpace (G s)]
  u : Canvas.Port G W k

attribute [instance] Sheet.norm Sheet.space Sheet.complete

namespace Sheet

variable (r : Sheet W k n)

abbrev V := ↥(r.c.space ℝ r.G)

def site (hk : 0 ≤ k) (hK : k ≤ K) (τ a : ℝ) (z : Z → Space) :
    Site r.V W (Cell n) Z K :=
  r.c.site r.G r.u hk hK (fun i => rate n τ a (z i))

def family : Family (Cell n) r.V := r.c.family ℝ r.G

theorem weights (hk : 0 ≤ k) (hK : k ≤ K) (τ a : ℝ) (z : Z → Space) (i : Z) :
    r.family.Weights ((r.site hk hK τ a z).P i) ((r.site hk hK τ a z).r i) :=
  r.c.weighted r.G _

end Sheet

structure Kernel (W E : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (b : ℕ) (γ c C : ℝ) where
  q : W →L[ℝ] E
  s : E →L[ℝ] W
  T : Point 2 → W →L[ℝ] W
  L : E ≃L[ℝ] E
  w : ∀ z, First.Layer (T z) q s L C ((b:ℝ)^(-γ))
  one : 1 ≤ C
  back : ∀ v, ‖L.symm v‖ ≤ C*b^3*‖v‖
  close : ∀ z, ‖z‖ ≤ c → ‖1-q.comp (w z).A‖ ≤ 1/2

structure Law (f : Kernel W E b γ c C) (x : Sheet W k (n*b)) (y : Sheet W k n)
    (A : x.V →L[ℝ] y.V) (μ D : ℝ) : Prop where
  step : x.c.Step y.c x.u y.u A μ f.T
  multi : ∀ t ∈ x.c.live, (∀ i : Cell (n*b), t ≠ {i}) → ∀ v : x.G t,
    Canvas.Column A (around n b 2) (D*(b:ℝ)^(-γ)) t v

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
