module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Small
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Compare the two terms of the stopped partition after taking the
Euclidean limit. Both the all-empty term and the omitted tails may
depend on the finite letter set. Their errors disappear before the
slope of the growing observation box enters the estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision

open Finset
open Shield.Frontier.Letter
open Real (exp)
open scoped Classical

open Filter Reference
open Meet.Taylor (table)
open UniqueCFT.Report (Law)
open scoped Topology

variable {X : Type} [Fintype X] {p q : Law X} {B y η δ : ℝ} {n : ℕ}

/-- The two readings use the same truncation. The first is the signed
sum and the second follows the empty choice at every scale. -/
def Retained (p q : Law X) (n : ℕ) (B y : ℝ) : Prop :=
  ∀ f : X → ℝ, (∀ z, |f z| ≤ 1) → ∀ ε > (0:ℝ),
    ∃ x z t : ℝ, |p.mean f - x| + |z - q.mean f| ≤ ε ∧ t*n ≤ 1 ∧ Stopped B y n t x z

theorem retained_of_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    (h : ∀ f : X → ℝ, (∀ z, |f z| ≤ 1) →
      ∃ x z t : ι → ℝ, Tendsto x l (𝓝 (p.mean f)) ∧ Tendsto z l (𝓝 (q.mean f)) ∧
        ∀ᶠ i in l, t i*n ≤ 1 ∧ Stopped B y n (t i) (x i) (z i)) :
    Retained p q n B y := by
  intro f hf ε hε
  obtain ⟨x,z,t,hx,hz,ht⟩ := h f hf
  have hlim : Tendsto (fun i => |p.mean f - x i| + |z i - q.mean f|) l (𝓝 0) := by
    simpa only [sub_self,abs_zero,add_zero] using
      ((tendsto_const_nhds (x := p.mean f)).sub hx).abs.add
        (hz.sub (tendsto_const_nhds (x := q.mean f))).abs
  obtain ⟨i,hi,hi'⟩ := (ht.and (hlim.eventually_le_const hε)).exists
  exact ⟨x i,z i,t i,hi',hi⟩

theorem Retained.bound (h : Retained p q n B (η/δ)) (hB : 0 ≤ B)
    (hδ : 0 < δ) (hη : δ ≤ η) (f : X → ℝ) (hf : ∀ z, |f z| ≤ 1) :
    |p.mean f - q.mean f| ≤ (B * exp 1 / η)*δ := by
  have hy : 1 ≤ η/δ := (one_le_div hδ).mpr hη
  have hη' := hδ.trans_le hη
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨x,z,t,he,ht,hx⟩ := h f hf ε hε
  have h₀ := (hx.error hy hB).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht) hB)
  have h₁ : |x-z| ≤ B * exp 1 / η * δ := by
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hy)
    exact h₀.trans_eq (by field_simp)
  have h₂ := abs_sub_le (p.mean f) x (q.mean f)
  have h₃ := abs_sub_le x z (q.mean f)
  linarith only [h₁,h₂,h₃,he]

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : ℕ → Letters A} {q₀ : Letters A} {hp : ∀ i, Trace.Strict (μ i)}
    {hq : Trace.Strict q₀} {b : ℝ} {M : ℕ}

/-- Only the cases with small total activity require an expansion. -/
def Local (hp : ∀ i, Trace.Strict (μ i)) (hq : Trace.Strict q₀) (b : ℝ)
    (M : ℕ) (η B : ℝ) : Prop :=
  ∀ i : ℕ, ∀ S : Finset Site, S.Nonempty → (S.card:ℝ)*((b^M)⁻¹)^i ≤ η →
    Retained (table (μ i) (hp i) S) (table q₀ hq S) S.card B (η / (S.card*((b^M)⁻¹)^i))

theorem Local.volume (h : Local hp hq b M η B) (hb : 0 < b) (hη : 0 < η) (hB : 0 ≤ B) :
    VolumeAt hp hq b M (max (B*exp 1/η) (2/η)) := by
  apply volume_of_small hη hb
  intro i S hS f hf
  rcases S.eq_empty_or_nonempty with h0|hn
  · subst S
    let z : ↥(∅ : Finset Site) → A := fun i => False.elim (notMem_empty _ i.property)
    have he : f = fun _ => f z := funext fun w => congrArg f (funext fun i =>
      False.elim (notMem_empty _ i.property))
    rw [he,Law.mean_const,Law.mean_const]
    simp
  have hc : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr hn
  exact (h i S hn hS).bound hB (by positivity) hS f hf

theorem uniform_of_local {ι : Type*} {P : ι → ℕ → Letters A} {Q : ι → Letters A}
    {hP : ∀ y i, Trace.Strict (P y i)} {hQ : ∀ y, Trace.Strict (Q y)}
    (h : ∀ y, Local (hP y) (hQ y) b (M+1) η B) (hb : 1 < b)
    (hη : 0 < η) (hB : 0 ≤ B) : Uniform hP hQ b M :=
  uniform (fun y => (h y).volume (zero_lt_one.trans hb) hη hB)
    (lt_of_lt_of_le (by positivity : 0 < 2/η) (le_max_right _ _)) hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision
end
