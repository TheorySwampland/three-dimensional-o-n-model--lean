module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Fixed.Error
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At this stage the incoming rate is only used on one cylinder at a time. A bound uniform in all finite supports is unnecessary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Fixed

open Finset Filter Reference Carrier MeasureTheory
open Shield.Frontier.Letter (Register)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Meet.Taylor (table)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Translation (Tilt Positive Approximates)
open Real (exp)
open scoped Classical Topology

set_option maxHeartbeats 1100000

variable {B : Type} [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {m L M : ℕ} {T : ℕ → Tilt (Word B m)} {s C η : ℝ} {q : Letters B}
    {J : Word B m → Law B} {K : ℕ → Word B m → Law B} {hq : Trace.Strict q}
    {X : Type} {p : ℕ → Letters B}

def Approximation (X : Type) (T : ℕ → Tilt (Word B m)) (s : ℝ) (J : Word B m → Law B)
    (K : ℕ → Word B m → Law B) (hq : Trace.Strict q) (L M : ℕ) (C : ℝ) : Prop :=
  ∀ S : Finset Site, S.Nonempty → ∀ g : (↥S → B) → ℝ, (∀ z, |g z| ≤ 1) →
    ∃ Z : ℕ → ℝ, Tendsto (fun i => Z i * (((width m:ℝ)^M)⁻¹)^i) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, 0 ≤ Z i ∧ ∃ N : ℕ, ∃ hN : S ⊆ box N, ∃ x z : ℕ → ℝ,
        Tendsto z atTop (𝓝 ((table q hq S).mean g)) ∧
        Tendsto (fun n => Precision.chart (T n) s J id K i (inside hN g) - x n) atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, ∃ d : ℕ, ∃ R : Register X, (∑ j ∈ range d, (R.stops j).card) ≤ S.card ∧
          Layer (Z i) L d (schedule C ((((width m:ℝ)^M)⁻¹)^i)) 0 R (x n) (z n)

omit [Nonempty B] in
theorem empty_entry (p : Letters B) (x : ↥(∅ : Finset Site) → B) :
    entries p ∅ x = 1 := by
  let _ : Unique (↥(∅ : Finset Site) → B) :=
    ⟨⟨x⟩,fun _ => funext fun i => False.elim (notMem_empty _ i.property)⟩
  have h := Meet.Reading.total p ∅
  rw [Fintype.sum_unique] at h
  exact h

omit [Nonempty B] in
theorem Approximation.words (h : Approximation X T s J K hq L M C)
    (hm : 1 < (width m:ℝ)) (hM : 0 < M)
    (hC : 0 ≤ C) (hη : 0 < η) (hc : 2*L*C*η ≤ 1)
    (hp : ∀ i : ℕ, ∀ S : Finset Site, ∀ N, ∀ hN : S ⊆ box N,
      ∀ g : (↥S → B) → ℝ, (∀ z, |g z| ≤ 1) →
      Tendsto (fun n => Precision.chart (T n) s J id K i (inside hN g)) atTop
        (𝓝 (∑ x, entries (p i) S x * g x))) :
    Contact.Words atTop p q := by
  intro S a
  rcases S.eq_empty_or_nonempty with hs | hs
  · subst S
    simp only [empty_entry]
    exact tendsto_const_nhds
  let g := fun x : ↥S → B => if x = a then (1:ℝ) else 0
  have hg : ∀ x, |g x| ≤ 1 := fun x => by unfold g; split <;> norm_num
  obtain ⟨Z,hZ,h₀⟩ := h S hs g hg
  refine convergence (X := X) hm hM (card_pos.mpr hs) hC hη hc ⟨Z,hZ,?_⟩
  filter_upwards [h₀] with i hi
  obtain ⟨hi,N,hN,x,z,hz,hx,h₁⟩ := hi
  refine ⟨hi,x,z,?_,?_,h₁⟩
  · have hv := (hp i S N hN g hg).sub hx
    simpa only [sub_sub_cancel,sub_zero,g,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] using hv
  simpa only [table,Law.mean,g,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] using hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Fixed
end
