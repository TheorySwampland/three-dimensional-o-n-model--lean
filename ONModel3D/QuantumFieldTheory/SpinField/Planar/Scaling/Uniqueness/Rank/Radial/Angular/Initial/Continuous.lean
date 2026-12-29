module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Initial.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Move
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The initial linear coefficient is continuous on the whole window.
The quadratic coefficient is continuous away from the two diagonals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

namespace Initial

variable {a : Sheet} {T : Type*} [TopologicalSpace T] {P : Set T}

private theorem cosine_at (g : Geometry K Δ) {x : Config 2 n} (hx : Good x)
    (q : Fin n → Bool) : ContinuousAt (fun z => cosine K Δ z q) x := by
  unfold cosine
  refine tendsto_finsetSum Finset.univ fun i _ => ?_
  exact tendsto_const_nhds.smul (state_smooth g.conformal i hx).continuousAt.tendsto

private theorem moving (g : Geometry K Δ) (q r : Fin n → Bool)
    {z : T → Config 2 n} (hz : Continuous z)
    (h : ∀ p ∈ P, Good (Fin.append (z p) a.z)) :
    ContinuousOn (fun p => Double.wedge (cosine K Δ (z p) q)
      (join K Δ r a.q (z p) a.z)) P := by
  have hc : Continuous (fun p => Fin.append (z p) a.z) := by
    refine continuous_pi fun i => ?_
    cases i using Fin.addCases with
    | left i => simp only [Fin.append_left]; exact (continuous_apply i).comp hz
    | right i => simp only [Fin.append_right]; exact continuous_const
  intro p hp
  have hv := h p hp
  have hp' : Good (z p) := by
    refine ⟨(Fin.append_injective_iff.mp hv.1).1,fun i => ?_,fun i => ?_⟩
    · simpa only [Fin.append_left] using hv.2.1 (Fin.castAdd _ i)
    · simpa only [Fin.append_left] using hv.2.2 (Fin.castAdd _ i)
  have hu (l : Fin (n+a.n) → Bool) :=
    (cosine_at g hv l).tendsto.comp (hc.tendsto p)
  apply ContinuousAt.continuousWithinAt
  exact Double.wedge_limit ((cosine_at g hp' q).tendsto.comp (hz.tendsto p))
    ((hu (Fin.append r a.q)).add (hu (Fin.append (fun i => !(r i)) a.q)) |>.const_smul (1/2:ℝ))

theorem linear_on (g : Geometry K Δ) (R : Region a) :
    ContinuousOn (linear K Δ a) R.site :=
  moving g ![true,false] ![true,false] continuous_two (fun _ hp => R.pair hp)

theorem quadratic_on (g : Geometry K Δ) (R : Region a) :
    ContinuousOn (quadratic K Δ a) R.clear := by
  have hh (b : Bool) : ContinuousOn (fun u => piece K Δ a u b) R.clear :=
    moving g (signs4 b) (signs4 (!b)) continuous_four (fun _ hu => R.quad hu)
  have hc : ContinuousOn (fun _ => (1/2:ℝ)) R.clear := continuousOn_const
  exact hc.smul ((hh true).add (hh false))

theorem first_integrable (g : Geometry K Δ) (R : Region a) {κ : Location → ℝ}
    (hκ : Continuous κ) : IntegrableOn (fun p => κ p • linear K Δ a p) R.site :=
  ContinuousOn.integrableOn_compact R.site_compact (hκ.continuousOn.smul (linear_on g R))

end Initial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
