module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Flow.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.General
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test.Lift
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Linear.Basic
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Rough
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test.Estimate

/-! The preliminary pair estimate for the normalized positive stacks.
Its constant is fixed before the separation cutoff and the ensemble.
The neighborhood used to lift each stack may still depend on both. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test

open Collision Filter
open FirstZero.Orbit (stage stage_le)
open FirstZero.Return (Tail)
open Collision.Probe (PairBound pairMap scale_average)
open Cloud (Stage)
open Collision.Ring (link)
open Collision.Evolution (Average Ensemble)
open Collision.Projection (Proper band full actual actualAt)

variable {ν : Path} {z : UnitFn}

theorem actual_bound_at {Γ : Ring.Gauge} (U : Tail) (Q : BudgetAt ν z Γ)
    (hn : (U.val : Filter ℕ) ≤ Γ.net) (W : Peak.Windows) (k : ℕ)
    {R s : ℝ} (hr : 10 ≤ R) (hs : Proper k s) (T : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ {δ : ℝ} (hδ : 0 < δ) {D : Ensemble}, Average D →
      (∀ S ∈ D.support, FitsAt Q (band W R hδ) S) →
      ∀ᶠ a in (stage U : Filter Stage),
        PairBound W a.2 (link (ν a.2) z a.2) (actualAt true D (ν a.2) z Γ k R s T a) M := by
  obtain ⟨C, hC, hc⟩ := rough_at Q W k
  have ht := div_pos (hs.scale_pos T) (Projection.unit_pos_at Γ (by linarith only [hr] : 0 < R) k)
  refine ⟨_, mul_pos ht hC, ?_⟩
  intro δ hδ D hD hf
  have hnet : Tendsto Prod.snd (stage U : Filter Stage) Γ.net :=
    ((tendsto_snd.mono_left curry_le_prod).mono_left (stage_le U)).mono_right hn
  have hb : ∀ᶠ a in (stage U : Filter Stage), ∀ S ∈ D.support,
      PairBound W a.2 (link (ν a.2) z a.2) (full (ν a.2) z S.absolute k R a) C := by
    refine (eventually_all_finset D.support).mpr fun S hS => ?_
    obtain ⟨r, hpos, he⟩ := hc hδ hr (hf S hS)
    filter_upwards [lift_full U ν z S.absolute k R W hpos, hnet.eventually he] with a ha hm i hi j hj
    exact ha (pairMap (link (ν a.2) z a.2 i j) i j) _ fun _ _ hEnds => hm hEnds i hi j hj
  filter_upwards [hb] with a ha
  exact scale_average (F := fun S => full (ν a.2) z S.absolute k R a) ht.le hD ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test
