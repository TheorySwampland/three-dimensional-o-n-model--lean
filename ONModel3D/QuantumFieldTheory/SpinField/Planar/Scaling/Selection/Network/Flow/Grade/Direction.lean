module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Stair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Restriction

/-! An injective map between insertion fields transports stationary representatives, including their Euler tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Filter
open Letter.Period Letter.Period.Magnetic
open Direction (Representative)
open scoped Topology

variable {ι X Ω : Type} [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {d e : Direction ι X} {T : X →L[ℝ] X}

structure Compatible (d e : Direction ι X) (T : X →L[ℝ] X) : Prop where
  injective : Function.Injective T
  point : ∀ n, T (d.point n) = e.point n
  relax : ∀ n x, T (d.relax n x) = e.relax n (T x)
  column : ∀ n i, T ∘ d.column n i =ᶠ[𝓝 (d.point (n+1))] e.column n i ∘ T

namespace Compatible

variable (h : Compatible d e T) (z : Representative d)

def push : Representative e where
  table k := T ∘ z.table k
  center k := by rw [Function.comp_apply,z.center,h.point]
  analytic k := (T.analyticAt _).comp (z.analytic k)
  restrict k := by
    filter_upwards [z.restrict k] with x hx
    simp only [Function.comp_apply,← h.relax]
    exact congrArg T hx

theorem velocity (k : ℕ) (i : ι) :
    T ∘ z.velocity k i =ᶠ[𝓝 0] (h.push z).velocity k i := by
  have ht := (z.analytic (k+1)).continuousAt
  rw [ContinuousAt,z.center] at ht
  exact (h.column k i).comp_tendsto ht

variable [DecidableEq ι] {Z : ι → MvPowerSeries ι ℝ} {M : ℕ} {C : Ω → X →L[ℝ] ℝ}

theorem motion (hm : (h.push z).Motion C Z M) :
    z.Motion (fun i => (C i).comp T) Z M := by
  intro k n hn ψ c
  refine (hm k n hn ψ c).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : C c ∘ (h.push z).velocity k i =ᶠ[𝓝 0] (C c).comp T ∘ z.velocity k i := by
    filter_upwards [h.velocity z k i] with x hx
    exact congrArg (C c) hx.symm
  rw [Germ.congr he]

variable [CompleteSpace X]

def evaluation (hz : ∀ i, MvPowerSeries.constantCoeff (Z i) = 0)
    (hC : ∀ x, (∀ i, C i x = 0) → x = 0)
    (hm : (h.push z).Motion C Z M) : Direction.Evaluation d Z M hz :=
  z.evaluation (C := fun i => (C i).comp T) hz (fun x hx => h.injective ((hC (T x) hx).trans (map_zero T).symm))
    (h.motion z hm)

end Compatible

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
