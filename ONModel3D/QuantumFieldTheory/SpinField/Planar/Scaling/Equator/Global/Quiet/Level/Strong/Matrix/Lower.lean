module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Matrix.Trial
public import UniqueCFT.Entropy.Contact.Gain
import UniqueCFT.Entropy.Kosaki.Sandwich
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Lower semicontinuity of mutual information under simultaneous
recovery. A single sequence realizes a dense collection of scalar
trial data, so Fatou's inequality applies to all positive parameters. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong

open Filter Set TopologicalSpace Equator.Loop.Time.Light
open UniqueCFT.Entropy.Kosaki (trialSet trialData TestSequence eventually_integral_ge_of_liminf)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology

private theorem select_samples {ι Z : Type*} [MetricSpace Z] {l : Filter ι}
    {Y : ℕ → ι → Z} {X : ℕ → Z} (h : ∀ k, Tendsto (Y k) l (𝓝 (X k)))
    {g : ι → Prop} (hg : ∃ᶠ i in l, g i) :
    ∃ v : ℕ → ι, (∀ n, g (v n)) ∧ ∀ k, Tendsto (fun n => Y k (v n)) atTop (𝓝 (X k)) := by
  let δ (n : ℕ) := 1/((n:ℝ)+1)
  have hp (n : ℕ) : 0 < δ n := by unfold δ; positivity
  have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hs (n : ℕ) : ∃ i, g i ∧ ∀ k ∈ Finset.range n, dist (Y k i) (X k) < δ n :=
    (hg.and_eventually ((eventually_all_finset _).mpr fun k _ =>
      Metric.tendsto_nhds.mp (h k) _ (hp n))).exists
  choose v hv hb using hs
  refine ⟨v,hv,fun k => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [eventually_gt_atTop k,ht.eventually_lt_const hε] with n hn he
  exact (hb n k (Finset.mem_range.mpr hn)).trans he

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)] {U : Ultrafilter ι}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : H →ₗᵢ[ℂ] Ultra.Space U E} {A : VonNeumannAlgebra H}
    {D : ∀ i, VonNeumannAlgebra (E i)}

variable {B : VonNeumannAlgebra H} {F : ∀ i, VonNeumannAlgebra (E i)}
    {Ω : H} {X : Ultra.sections E}

theorem Local.mutual_lower {n : ι → ℕ} (hn : Tendsto n U atTop)
    (ha : Local J A D) (hb : Local J B F)
    (hX : Ultra.vector U X = J Ω) (hx : ∀ i, ‖X.val i‖ = 1)
    (hf : FiniteInfo Ω A B) (hi : ∀ i, FiniteInfo (X.val i) (D i) (F i))
    {r : ℝ} (hr : r < mutualInfo Ω A B) :
    ∀ᶠ i in U, r < mutualInfo (X.val i) (D i) (F i) := by
  classical
  by_contra h
  let Z := trialSet Ω A B
  have hz : Z.Nonempty := range_nonempty _
  let _ : Nonempty Z := hz.to_subtype
  let z := denseSeq Z
  choose a he using fun k => (show ∃ u : Trial A B, trialData Ω u = (z k).val from (z k).property)
  choose b ht using fun k => ha.trial hn hb hX (a k)
  obtain ⟨v,hv,hb⟩ := select_samples ht (not_eventually.mp h)
  let R (m : ℕ) := resolvent (X.val (v m)) (D (v m)) (F (v m))
  have hs : TestSequence R :=
    ⟨fun _ => hi _,fun _ _ hm => resolvent_lower (hx _) _ _ hm,
      fun _ _ hm => resolvent_upper (hx _) _ _ hm⟩
  have hl (t : ℝ) (ht' : 0 < t) : resolvent Ω A B t ≤ liminf (fun m => R m t) atTop := by
    let L (x : ℝ × ℝ × ℝ) := 2*x.1 - (t*x.2.1 + x.2.2)
    have hc : Continuous L := by unfold L; fun_prop
    have hu : IsBoundedUnder (· ≤ ·) atTop (fun m => R m t) :=
      isBoundedUnder_of_eventually_le (.of_forall fun m => hs.upper m t ht')
    apply ciSup_le
    intro u
    refine (denseRange_denseSeq Z).induction_on (p := fun x =>
      L x.val ≤ liminf (fun m => R m t) atTop) ⟨trialData Ω u,u,rfl⟩
        (isClosed_le (hc.comp continuous_subtypeVal) continuous_const) ?_
    intro k
    change L (z k).val ≤ _
    rw [← he]
    have hh := (hc.tendsto _).comp (hb k)
    exact hh.liminf_eq.symm.le.trans (liminf_le_liminf
      (.of_forall fun m => (b k (v m)).le_resolvent (hx _) ht')
      hh.isBoundedUnder_ge hu.isCoboundedUnder_ge)
  obtain ⟨m,hm⟩ := (eventually_integral_ge_of_liminf hs.integrable hf hs.positive
    (hs.inner_integrand hl) (half_pos (sub_pos.mpr hr))).exists
  change mutualInfo Ω A B - _ ≤ mutualInfo (X.val (v m)) (D (v m)) (F (v m)) at hm
  exact hv m (by linarith only [hr,hm])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong
