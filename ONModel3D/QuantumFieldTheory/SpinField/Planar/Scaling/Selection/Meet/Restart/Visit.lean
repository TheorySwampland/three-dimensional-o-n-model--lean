module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Exact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Visit
import Mathlib.Topology.Sequences

/-! Two successive finite lattice limits supply actual visits of the
stationary word table. The visit can be chosen separately for each
box. All members of the approximating sequence pass the free-box
test, even when its convergence is non-uniform in the depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart

open Reference Terminal MeasureTheory Filter
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open scoped Classical Topology

variable {A : Type} [Fintype A] {r N n t j : ℕ} {d : Site} {M L : ℕ}
    {T : Site → Word A r → Law A} {δ : ℝ}

theorem extent_add (r n t : ℕ) :
    Tree.combine (Tree.extent r t) (Tree.extent r n) = Tree.extent r (n+(t+1)) := by
  have h : width (Tree.combine (Tree.extent r t) (Tree.extent r n)) =
      width (Tree.extent r (n+(t+1))) := by
    rw [Tree.width_combine,Tree.width_extent,Tree.width_extent,Tree.width_extent,← pow_add]
    congr 1
    omega
  unfold width at h
  omega

variable [MeasurableSpace A]

theorem small_eq {P : Recovery.Letter.Sensor A d M} {Q : Recovery.Letter.Sensor A d L}
    (h : M = L) (he : ∀ σ, P.read σ = Q.read σ) (hs : Q.Small j (domain j) δ) :
    P.Small j (domain j) δ := by
  subst L
  have hq : P = Q := by
    cases P
    cases Q
    congr 1
    exact funext he
  exact hq.symm ▸ hs

theorem small_iterate {Q : Recovery.Letter.Sensor A d L}
    (hs : (Tree.iterate T Q (n+(t+1))).output.Small j (domain j) δ) :
    (Tree.iterate T (Tree.iterate T Q n).output t).output.Small j (domain j) δ := by
  refine small_eq ?_ (fun σ => ?_) hs
  · rw [← Tree.combine_assoc,extent_add]
  rw [Tree.iterate_read,Tree.iterate_read,Tree.iterate_read,← Function.iterate_add_apply,
    show t+1+(n+1) = n+(t+1)+1 by omega]

variable {ι : Type} {l : Filter ι} [l.NeBot] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {c : ι → Site} {R : ι → ℕ}
    {Q : ∀ i, Recovery.Letter.Sensor A (c i) (R i)}
    {K : Channel (width r) A} {p q : Letters A}

theorem Samples.visits (hc : Mixing.Interior K) (h : Samples l ν Q p)
    (he : ∀ V x, Tendsto (fun n => entries (K.push^[n] p) V x) atTop (𝓝 (entries q V x)))
    (hs : ∀ᶠ n in atTop, ∀ᶠ i in l,
      (Tree.iterate (rule hc) (Q i) n).output.Small j (domain j) δ) (t : ℕ) :
    Tree.Visits ν q.toMeasure id (Tree.power (rule hc) t) j δ := by
  intro N _
  let D := Tree.combine N (Tree.extent r t)
  let P (n : ℕ) (i : ι) := (Tree.iterate (rule hc) (Q i) n).output
  let W : Set (Word A D → ℝ) := {v | ∃ n i, v = (P n i).mass ν ∧
    (Tree.iterate (rule hc) (P n i) t).output.Small j (domain j) δ}
  have hm : ∀ᶠ n in atTop, entries (K.push^[n+1] p) (box D) ∈ closure W := by
    filter_upwards [(tendsto_add_atTop_nat (t+1)).eventually hs] with n hn
    have hv : Tendsto (fun i => (P n i).mass (n := D) ν) l
        (𝓝 (entries (K.push^[n+1] p) (box D))) :=
      tendsto_pi_nhds.mpr (h.iterate hc n D)
    exact mem_closure_of_tendsto hv (hn.mono fun i hi =>
      ⟨n,i,rfl,small_iterate (T := rule hc) (n := n) (t := t) (Q := Q i) hi⟩)
  have hq : entries q (box D) ∈ closure W :=
    isClosed_closure.mem_of_tendsto (tendsto_pi_nhds.mpr fun v =>
      (he (box D) v).comp (tendsto_add_atTop_nat 1)) hm
  obtain ⟨v,hv,hv'⟩ := mem_closure_iff_seq_limit.mp hq
  choose n i hn hi using hv
  refine ⟨fun k => c (i k),fun k => Tree.combine (Tree.extent r (n k)) (R (i k)),
    fun k => P (n k) (i k),?_,Eventually.of_forall hi⟩
  intro w
  exact (tendsto_pi_nhds.mp hv' w).congr fun k => congrFun (hn k) w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart
