module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector.Fixed
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Assembly.Inner
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing.Quarter
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.Window

/-! Every bad subsequence in the iterated inner limit would give a
realizing sequence for the same primary law. The history, the compact
scalar reader and the intermediate eighth moment are retained along
that sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector

open QuantumFieldTheory.SpinField Critical Planar.Scaling Planar.Scaling.Thermal
open Equator.Rigid (normalizedKernel)
open Equator.Law (dimension)
open Dose.Recovery (candidate)
open Dose.Leg (Geometry)
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_boundary)
open PhaseDiagram Filter MeasureTheory
open Projection (mesh dyadic)
open Determinant (insertion)
open scoped Topology

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest} {ρ τ : ℝ}

theorem inner_fixed (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hτ : 0 < τ) (hτ' : τ ≤ 95/32) (T : Assembly.Trajectory ν hS f ρ τ)
    (hi : Determinant.Initial betaChi T.s (fun i => Orbit.window ν hS f (T.pos i)))
    (g : Geometry (normalizedKernel T.inner) (dimension f T.inner))
    (j : Fin 3) (b : Bool) (k : Fin 2) (c : ℝ) {n : ℕ} (hn : 128 ≤ n) :
    let d := candidate f T.inner
    let a := coefficient (dimension f T.inner) d c b
    let X := fun i => Orbit.window ν hS f (T.pos i)
    Tendsto (fun q : ℕ × ℕ => quotient ν
      (insertion ν T.s (fun i => T.n i - T.k q.1) X q.2)
      (Pairing.spacing T.s T.n T.k q) j b a k n) (atTop.curry atTop)
      (𝓝 (rate (residual j (Unit.epsilon g d) d c b) b n)) := by
  have he : ν = XY.freeState betaChi := free_unique hν free_boundary
  subst ν
  let N := XY.freeState betaChi
  intro d a X
  have hl : ∀ᶠ i in atTop, DependsOn (X i) (box (T.s i) : Set Site) := by
    filter_upwards [T.grow.eventually_ge_atTop 3] with i h₃
    exact Orbit.window_local N hS f (T.pos i) h₃
  obtain ⟨M,hM⟩ := Pairing.quarter Moment.Leg.critical hτ.le hτ' T.grow T.peak.scale
    hl hi T.inside a
  have hh : ∀ᶠ q : ℕ × ℕ in atTop.curry atTop, Orbit.History (dyadic N T.s X q.2)
      0 (T.n q.2-T.k q.1) ((2:ℝ)^τ) 1 2 :=
    eventually_curry_iff.mpr (.of_forall (Projection.inner_record T.inside))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  by_contra hbad
  obtain ⟨q,hq,h₂,h₃,h⟩ := T.extract hν hf
    ((not_eventually.mp hbad).and_eventually
      (hh.and (hM.and (Pairing.spacing_small T.s T.k T.peak.scale))))
  let p := Ultrafilter.of (atTop : Filter ℕ)
  have hk : (p : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let I := fun i => (q i).2
  let m := fun i => T.n (I i) - T.k (q i).1
  let r := T.s ∘ I
  let u := fun i => mesh T.s (fun l => T.n l - T.k (q i).1) (q i).2
  let s := fun i => Pairing.spacing T.s T.n T.k (q i)
  let Y := fun i => X (q i).2
  let Z := fun i => insertion N T.s (fun l => T.n l - T.k (q i).1) X (q i).2
  have hg : Tendsto r (p : Filter ℕ) atTop := (T.grow.comp h₂).mono_left hk
  have hm : Tendsto m (p : Filter ℕ) atTop := h₃.mono_left hk
  have hu (i) : u i = 2*s i := (Pairing.twice_spacing T.s T.n T.k (q i)).symm
  have hs : Tendsto s (p : Filter ℕ) atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left _ (by positivity)) hg
  have ha : Compact.Input N p u r Y τ ((2:ℝ)^τ * 2) :=
    Projection.window_input hν hS hf (fun i => T.pos (I i)) hg hτ.le hτ' hm one_pos zero_lt_two
      (.of_forall fun i => (hq i).2.1) (.of_forall fun i => rfl)
  have hy (i) : Unit.Scalar (Y i) := by
    dsimp only [Y,X,N]
    exact Orbit.window_scalar _ hS f _
  have ho := scalar hν hS hf T.primary h hk ha hτ (by linarith only [hτ'])
    (.of_forall hy)
    (.of_forall fun i => by dsimp only [Y,X,N]; exact Orbit.window_mean _ hS f _)
    (.of_forall fun i => by dsimp only [Y,X,N]; exact Orbit.window_positive _ hS f _) g
  have hZ : ∀ᶠ i in p, DependsOn (Z i) (box (s i/8) : Set Site) := by
    filter_upwards [((h₂.eventually hl).filter_mono hk)] with i hI
    exact Projection.normalized_depends
      (hI.mono (Finset.coe_subset.mpr (Cut.box_subset (hq i).2.2.2)))
  have hσ (i) : Unit.Scalar (Z i) := by
    intro U σ
    have hi' := hy i U σ
    dsimp only [Y] at hi'
    simp only [Z,insertion,Projection.normalized,ContinuousMap.smul_apply,hi']
  have hw : ∀ᶠ i in p, Direction.moment N 8 (Determinant.predict betaChi
      (box (s i/4-1)) (Z i - a • 1)) ≤ M := by
    refine .of_forall fun i => ?_
    exact (hq i).2.2.1
  have ht := fixed hν hS hf T.primary h hk hu hs hZ (.of_forall hσ) ho hn j d c b k
    (Unit.fixed g d _) hw
  obtain ⟨i,hi'⟩ := (Metric.tendsto_nhds.mp ht ε hε).exists
  apply (hq i).1
  exact hi'

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector
end
