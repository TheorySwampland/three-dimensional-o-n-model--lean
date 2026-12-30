module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Predict.Fixed
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Start
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common finite spatial observation approximates all late moving
predictions. Therefore the full clipped vectors follow the iterated
posterior of the stationary channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Predict

open Filter Finset MeasureTheory Reference
open Meet.Reading (Hilbert positive project cubes)
open Meet.Reading.Orbit (step source)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Spatial (clipped)
open Chain.Scale.Report.Gain.Carrier.Contact (Words Follows follows_expand)
open Chain.Scale.Report.Gain
open scoped Classical Topology
open NonGaussian Real
open Chain.Scale.Report.Gain.Interior (Interval)

private theorem vanishing {c : ℝ} (hc : 0 < c) (C : ℝ) (j N : ℕ) :
    Tendsto (fun n : ℕ => (j:ℝ)*(C*(1+(n:ℝ))*exp (-(c*((n:ℝ)-N)))*1)) atTop (𝓝 0) := by
  have hr := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)
  have h₀ := tendsto_pow_const_mul_const_pow_of_lt_one 0 (Real.exp_pos _).le hr
  have h₁ := tendsto_pow_const_mul_const_pow_of_lt_one 1 (Real.exp_pos _).le hr
  have h := (h₀.add h₁).const_mul ((j:ℝ)*C*exp (c*N))
  rw [add_zero,mul_zero] at h
  refine h.congr fun n => ?_
  rw [pow_zero,pow_one,← Real.exp_natCast_mul,show -(c*((n:ℝ)-N)) = c*N+n*(-c) by ring,
    Real.exp_add]
  ring

def Uniform (ν : ProbabilityMeasure (SpinConfiguration 2)) (η : ℝ) : Prop :=
  ∀ j N : ℕ, ∀ ε > (0:ℝ), ∃ n : ℕ,
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {m R S : ℕ} {K : Channel (width m) A} {κ δ : ℝ} {q : ℕ → Letters A}
      (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ)
      (hR : N ≤ R) (hS : N ≤ S), n ≤ R → n ≤ S → δ ≤ η →
      (∀ i < j, K.push (q i) = q (i+1)) →
      (∀ i < j, ∀ a ≥ 4, Tree.Visits ν (q 0).toMeasure id (Tree.power (Meet.Terminal.rule hc) i) a δ) →
      ∀ f : Word A N → ℝ, (∀ x, |f x| ≤ 1) →
      ‖(Hilbert.tests (q j)).expand (box R) (clipped hc hκ hq hR f j) -
        (Hilbert.tests (q j)).expand (box S) (clipped hc hκ hq hS f j)‖ ≤ ε

theorem uniform {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), Uniform ν η := by
  obtain ⟨η,C,c,hη,_,hc,h⟩ := Spatial.approximation hν
  refine ⟨η,hη,fun j N ε hε => ?_⟩
  obtain ⟨n,hn⟩ := eventually_atTop.mp ((vanishing hc C j N).eventually_le_const (half_pos hε))
  refine ⟨n,?_⟩
  intro A _ _ _ _ m R S K κ δ q hk hκ hq hR hS hnR hnS hδ hs hv f hf
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  have : BorelSpace A := ⟨by
    rw [borel_eq_top_of_discrete]
    exact top_le_iff.mp fun _ _ => MeasurableSet.of_discrete⟩
  have hh {r : ℕ} (hr : N ≤ r) (hnr : n ≤ r) :=
    (h hk hκ hq hr f hs zero_le_one hf hδ (fun i hi h₁ => hv i hi r (by omega))).trans (hn r hnr)
  have hhR := hh hR hnR
  have hhS := hh hS hnS
  rw [norm_sub_rev] at hhR
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hhR hhS).trans_eq (add_halves ε))

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m N : ℕ} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
    {p : Letters A} {κ : ℝ} (hκ : 0 < κ) (hp : Lower p κ) (f : Word A N → ℝ)
    {σ : Type*} {l : Filter σ} {S : σ → ℕ} {q : σ → ℕ → Letters A}
    (hq : ∀ t j, Lower (q t j) κ)
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η δ : ℝ}

def Along (l : Filter σ) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hc : Meet.Mixing.Interior K) (κ δ : ℝ) (q : σ → ℕ → Letters A) : Prop :=
  ∀ j, ∀ᶠ t in l, ∃ (L₀ T b a : ℕ) (d : ℝ) (p : ℕ → Letters A),
    j < T ∧ Interval ν hc κ δ L₀ T b a d p (q t)

include hp in
theorem Uniform.moving (h : Uniform ν η) (hδ : δ ≤ η) (hk : K.push p = p)
    (hf : ∀ x, |f x| ≤ 1) (hs : ∀ t, N ≤ S t) (ht : Tendsto S l atTop)
    (hw : ∀ j, Words l (fun t => q t j) p) (ha : Along l ν hc κ δ q) (j : ℕ) :
    Follows l (fun t => q t j) p (fun t => (Hilbert.tests (q t j)).expand (box (S t))
      (clipped hc hκ (hq t) (hs t) f j))
      ((step hk ^ j) ((Hilbert.tests p).expand (box N) f)) := by
  refine Follows.of_close fun ε hε => ?_
  obtain ⟨n,hn⟩ := h j N ε hε
  have hr := fixed hc hκ hp f hk (fun s : ℕ => Nat.le_add_left N s) (tendsto_add_atTop_nat N) j
  obtain ⟨R,hR,h₁⟩ := ((eventually_ge_atTop n).and
    ((tendsto_iff_dist_tendsto_zero.mp hr).eventually_le_const hε)).exists
  let hR' : N ≤ R+N := Nat.le_add_left _ _
  refine ⟨_,_,follows_expand (finite hc hκ hp f hq hw hR' j),?_,?_⟩
  · filter_upwards [ht.eventually_ge_atTop n,ha j] with t h₁ h₂
    obtain ⟨_,_,_,_,_,_,hj,I⟩ := h₂
    exact hn hc hκ (hq t) (hs t) hR' h₁ (by omega) hδ
      (fun i hi => (I.step i (hi.trans hj)).2) (fun i hi => I.initial.2 i (hi.trans hj)) f hf
  · rw [dist_eq_norm,norm_sub_rev] at h₁
    exact h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Predict
end
