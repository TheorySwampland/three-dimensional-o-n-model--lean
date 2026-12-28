module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Sample.Paid

/-! Sample the three endpoint blocks with their common assignments,
then average the signed stacks and their absolute companions with the
same finite distribution. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test

open Collision Filter
open FirstZero.Orbit (stage stage_le)
open FirstZero.Return (Tail)
open Collision.Probe (Paid paid_sum paid_of_fixed)
open Cloud (Stage)
open Collision.Ring (Stack link)
open Collision.Evolution (Ensemble Average)
open Collision.Projection (full combined)

variable (U : Tail) {ν : Path} {z : UnitFn} {Γ : Ring.Gauge} {Q : BudgetAt ν z Γ}
    {A : Evolution.Band} {S : Stack}

theorem full_paid_at (hn : (U.val : Filter ℕ) ≤ Γ.net) (hf : FitsAt Q A S) (W : Peak.Windows)
    (k : ℕ) (R η : ℝ) {K u : ℝ} (hK : 0 < K) (hu : 0 < u) :
    ∀ᶠ a in (stage U : Filter Stage), Paid W a.2 (link (ν a.2) z a.2) η K u
      (full (ν a.2) z S k R a) (full (ν a.2) z S.absolute k R a) := by
  have ht : Tendsto Prod.snd (stage U : Filter Stage) Γ.net :=
    ((tendsto_snd.mono_left curry_le_prod).mono_left (stage_le U)).mono_right hn
  filter_upwards [ht.eventually (fixed_paid_at hf W η hK hu)] with a ha
  exact paid_of_fixed (ν a.2) z S k R a ha

theorem combined_paid_at (hn : (U.val : Filter ℕ) ≤ Γ.net) {D : Ensemble} (hD : Average D)
    (hf : ∀ S ∈ D.support, FitsAt Q A S)
    (W : Peak.Windows) (k : ℕ) (R η : ℝ) {K u : ℝ} (hK : 0 < K) (hu : 0 < u) :
    ∀ᶠ a in (stage U : Filter Stage), Paid W a.2 (link (ν a.2) z a.2) η K u
      (combined false D (ν a.2) z k R a) (combined true D (ν a.2) z k R a) := by
  have hh : ∀ᶠ a in (stage U : Filter Stage), ∀ S ∈ D.support,
      Paid W a.2 (link (ν a.2) z a.2) η K u (full (ν a.2) z S k R a) (full (ν a.2) z S.absolute k R a) :=
    (eventually_all_finset D.support).mpr fun S hS => full_paid_at U hn (hf S hS) W k R η hK hu
  filter_upwards [hh] with a ha
  exact paid_sum hD.nonneg (F := fun S => full (ν a.2) z S k R a)
    (H := fun S => full (ν a.2) z S.absolute k R a) ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test
