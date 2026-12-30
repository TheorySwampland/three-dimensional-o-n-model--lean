module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Probe.Linear
import Mathlib.Tactic.Positivity

/-! Probe readings pass to limits of the finite word laws. Truncate
the translated layers first, then use the same finite substitutions at
every stage. There is no limit of infinite conditionals to identify. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Probe

open Filter Finset MeasureTheory Reference
open Contact (Follows Words)
open Meet.Reading (Hilbert positive)
open Recovery.Letter (Word)
open Real (exp)
open scoped Classical RealInnerProductSpace Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ι : Type*} {l : Filter ι} {p : Letters A} {q : ι → Letters A}
    {κ d D : ℝ} {f : ∀ r, Word A r → ℝ} {F : ι → ∀ r, Word A r → ℝ}

private theorem replace_follows (hκ : 0 < κ) (hp : Lower p κ) (hq : ∀ i, Lower (q i) κ)
    {V : ∀ i, Hilbert (q i)} {W : Hilbert p} (hv : Follows l q p V W) (a : A) :
    Follows l q p (fun i => replace a (V i)) (replace a W) := by
  intro ε hε
  have hs := Real.sqrt_pos.mpr hκ
  obtain ⟨S,G,g,h₁,h₂,h₃⟩ := hv (Real.sqrt κ * ε) (mul_pos hs hε)
  have hu {r : Letters A} (hr : Lower r κ) (X : Hilbert r) (u : (↥S → A) → ℝ)
      (hx : ‖X - (Hilbert.tests r).expand S u‖ ≤ Real.sqrt κ * ε) :
      ‖replace a X - (Hilbert.tests r).expand (S.erase 0) (u ∘ restore a S)‖ ≤ ε := by
    rw [← replace_expand hκ hr,← replace_sub hκ hr]
    exact (mul_le_mul_iff_right₀ hs).mp ((replace_bound hκ hr a _).trans hx)
  refine ⟨S.erase 0,fun i => G i ∘ restore a S,g ∘ restore a S,fun w => h₁ _,?_,hu hp W g h₃⟩
  filter_upwards [h₂] with i hi
  exact hu (hq i) (V i) (G i) hi

private theorem root_follows (hh : Homogeneous p) (h : ∀ i, Homogeneous (q i))
    (hd : 0 < d) (hf : Decays p 2 d D f) (hF : ∀ᶠ i in l, Decays (q i) 2 d D (F i))
    (he : ∀ r x, Tendsto (fun i => F i r x) l (𝓝 (f r x))) :
    Follows l q p (fun i => root (h i) (F i)) (root hh f) := by
  obtain ⟨C,_,hr⟩ := layer_budget hd
  let B := |D| + 1
  have hB : 0 < B := by unfold B; positivity
  have hD : D ≤ B := (le_abs_self D).trans (le_add_of_nonneg_right zero_le_one)
  refine Contact.Follows.of_close fun ε hε => ?_
  have ht : Tendsto (fun n : ℕ => C*B*exp (-(d/32*(n:ℝ)))) atTop (𝓝 0) := by
    have h₂ : Tendsto (fun n : ℕ => d/32*(n:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
    simpa only [mul_zero,Function.comp_def] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp h₂).const_mul (C*B)
  obtain ⟨n,hn⟩ := (ht.eventually_lt_const hε).exists
  have hb {r : Letters A} (hu : Homogeneous r) {a : ∀ r, Word A r → ℝ} (ha : Decays r 2 d D a) :
      ‖root hu a - ∑ j ∈ range (n/16+1), touch hu a 0 j‖ ≤ ε := by
    have hs := touch_summable hu hd le_rfl ha 0
    have he : root hu a - ∑ j ∈ range (n/16+1), touch hu a 0 j = reserve hu a 0 n :=
      (eq_sub_of_add_eq' (hs.sum_add_tsum_nat_add (n/16+1))).symm
    obtain ⟨_,h₂,h₃⟩ := hr hu le_rfl hB (ha.mono le_rfl le_rfl hD) (Nat.zero_le n)
    rw [he]
    exact (Meet.Reading.Orbit.Moment.two_le le_rfl h₂).trans (h₃.trans hn.le)
  have hs (r : ℕ) : Follows l q p (fun i => touch (h i) (F i) 0 r) (touch hh f 0 r) :=
    Contact.Follows.sum _ fun u _ => (Contact.follows_expand (he r)).translate h hh u
  refine ⟨fun i => ∑ j ∈ range (n/16+1), touch (h i) (F i) 0 j,
    ∑ j ∈ range (n/16+1), touch hh f 0 j,Contact.Follows.sum _ fun r _ => hs r,?_,hb hh hf⟩
  filter_upwards [hF] with i hi
  exact hb (h i) hi

theorem tendsto [l.NeBot] (hκ : 0 < κ) (hp : Lower p κ) (hh : Homogeneous p)
    (hq : ∀ i, Lower (q i) κ) (h : ∀ i, Homogeneous (q i)) (j : Index A) (hd : 0 < d)
    (hw : Contact.Words l q p) (hF : ∀ᶠ i in l, Decays (q i) 2 d D (F i))
    (he : ∀ r x, Tendsto (fun i => F i r x) l (𝓝 (f r x))) :
    Tendsto (fun i => read (h i) j (F i)) l (𝓝 (read hh j f)) := by
  have hf := Contact.decays_limit hw (fun i => positive (hq i) hκ) (positive hp hκ) (by decide) hF he
  have hr := root_follows hh h hd hf hF he
  have ht (a : A) := replace_follows hκ hp hq hr a
  exact (Contact.follows_word j.1.1 j.1.2).inner hw ((ht j.2.1).sub (ht j.2.2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Probe
end
