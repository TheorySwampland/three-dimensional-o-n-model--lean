module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Unit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Test.Lift
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Linear.Basic
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Rough
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Estimate

/-! The preliminary pair estimate for the normalized positive stacks.
Its constant is fixed before the separation cutoff and the ensemble.
The neighborhood used to lift each stack may still depend on both. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Test

open Collision Filter
open Return (Tail)
open Collision.Probe (PairBound rough pairMap scale_average)
open Cloud (Stage mesh_limit)
open Collision.Ring (link)
open Collision.Evolution (Budget Fits Average Ensemble)
open Collision.Projection (Proper band full actual)

variable {ν : State} {z : UnitFn} {Δ : ℝ}

theorem actual_bound (U : Tail) (Q : Budget ν z Δ) (W : Peak.Windows) (k : ℕ)
    {R s : ℝ} (hr : 10 ≤ R) (hs : Proper k s) (T : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ {δ : ℝ} (hδ : 0 < δ) {D : Ensemble}, Average D →
      (∀ S ∈ D.support, Fits Q (band W R hδ) S) →
      ∀ᶠ a in (stage U : Filter Stage),
        PairBound W a.2 (link ν z a.2) (actual true D ν z Δ k R s T a) M := by
  obtain ⟨C, hC, hc⟩ := rough Q W k
  have ht := div_pos (hs.scale_pos T) (Projection.unit_pos Δ (by linarith only [hr] : 0 < R) k)
  refine ⟨_, mul_pos ht hC, ?_⟩
  intro δ hδ D hD hf
  have hb : ∀ᶠ a in (stage U : Filter Stage), ∀ S ∈ D.support,
      PairBound W a.2 (link ν z a.2) (full ν z S.absolute k R a) C := by
    refine (eventually_all_finset D.support).mpr fun S hS => ?_
    obtain ⟨r, hpos, he⟩ := hc hδ hr (hf S hS)
    filter_upwards [lift_full U ν z S.absolute k R W hpos,
      (mesh_limit.mono_left (cluster_le U)).eventually he] with a ha hm i hi j hj
    exact ha (pairMap (link ν z a.2 i j) i j) _ fun _ _ hEnds => hm hEnds i hi j hj
  filter_upwards [hb] with a ha
  exact scale_average (F := fun S => full ν z S.absolute k R a) ht.le hD ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Test
