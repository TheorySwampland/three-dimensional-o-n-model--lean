module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Sample.Paid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Fixed

/-! Sample the three endpoint blocks with their common assignments,
then average the signed stacks and their absolute companions with the
same finite distribution. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Test

open Collision Filter
open Return (Tail)
open Collision.Probe (Paid paid_sum fixed_paid_at paid_of_fixed)
open Cloud (Stage)
open Collision.Ring (Stack link)
open Collision.Evolution (Fits FitsAt Budget BudgetAt Band Ensemble Average)
open Collision.Projection (full combined)

section

variable (U : Tail) {ν : State} {z : UnitFn} {Γ : Ring.Gauge} {Q : BudgetAt ν z Γ}
    {A : Band} {S : Stack}

theorem full_paid_at (hn : (U.val : Filter ℕ) ≤ Γ.net) (hf : FitsAt Q A S) (W : Peak.Windows)
    (k : ℕ) (R η : ℝ) {K u : ℝ} (hK : 0 < K) (hu : 0 < u) :
    ∀ᶠ a in (stage U : Filter Stage), Paid W a.2 (link ν z a.2) η K u
      (full ν z S k R a) (full ν z S.absolute k R a) := by
  have ht : Tendsto Prod.snd (stage U : Filter Stage) Γ.net :=
    ((tendsto_snd.mono_left curry_le_prod).mono_left (stage_le U)).mono_right hn
  filter_upwards [ht.eventually (fixed_paid_at hf W η hK hu)] with a ha
  exact paid_of_fixed ν z S k R a ha

theorem combined_paid_at (hn : (U.val : Filter ℕ) ≤ Γ.net) {D : Ensemble} (hD : Average D)
    (hf : ∀ S ∈ D.support, FitsAt Q A S)
    (W : Peak.Windows) (k : ℕ) (R η : ℝ) {K u : ℝ} (hK : 0 < K) (hu : 0 < u) :
    ∀ᶠ a in (stage U : Filter Stage), Paid W a.2 (link ν z a.2) η K u
      (combined false D ν z k R a) (combined true D ν z k R a) := by
  have hh : ∀ᶠ a in (stage U : Filter Stage), ∀ S ∈ D.support,
      Paid W a.2 (link ν z a.2) η K u (full ν z S k R a) (full ν z S.absolute k R a) :=
    (eventually_all_finset D.support).mpr fun S hS => full_paid_at U hn (hf S hS) W k R η hK hu
  filter_upwards [hh] with a ha
  exact paid_sum hD.nonneg (F := fun S => full ν z S k R a)
    (H := fun S => full ν z S.absolute k R a) ha

end

variable (U : Tail) {ν : State} {z : UnitFn} {Δ : ℝ} {Q : Budget ν z Δ} {A : Band} {S : Stack}

theorem full_paid (hf : Fits Q A S) (W : Peak.Windows) (k : ℕ) (R η : ℝ)
    {K u : ℝ} (hK : 0 < K) (hu : 0 < u) :
    ∀ᶠ a in (stage U : Filter Stage), Paid W a.2 (link ν z a.2) η K u
      (full ν z S k R a) (full ν z S.absolute k R a) :=
  full_paid_at U (Γ := Ring.homogeneous Δ) U.property hf.general W k R η hK hu

theorem combined_paid {D : Ensemble} (hD : Average D) (hf : ∀ S ∈ D.support, Fits Q A S)
    (W : Peak.Windows) (k : ℕ) (R η : ℝ) {K u : ℝ} (hK : 0 < K) (hu : 0 < u) :
    ∀ᶠ a in (stage U : Filter Stage), Paid W a.2 (link ν z a.2) η K u
      (combined false D ν z k R a) (combined true D ν z k R a) :=
  combined_paid_at U (Q := Q.general) U.property hD (fun S hS => (hf S hS).general) W k R η hK hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Test
