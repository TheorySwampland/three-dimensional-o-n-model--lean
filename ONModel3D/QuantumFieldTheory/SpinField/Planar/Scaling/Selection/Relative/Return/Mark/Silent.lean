module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Experiment

import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Gradient
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Restrict

/-! A zero root gradient makes the first posterior coefficient
vanish in the original experiment. The signed center law has
a unique normalized differential, so every original word is silent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Setup

open Critical Reference Meet.Reading Meet.Reading.Orbit
open Reference.Action.Series MvPowerSeries Module Filter
open LocalTest (regular reverse label)
open Insertion (finiteWeights)
open Insertion.Variation (covariance_zero)
open Meet.Restart.Layer (gradient average unitTest potential_zero shiftMap)
open NonGaussian (betaChi)
open scoped Topology RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    (s : Setup v r)

include s in
private theorem response_of_zero_gradient (j : Fin r) {g : regular v.fixed}
    (hg : gradient v.homogeneous v.estimates 0 g = 0) (f : regular v.fixed) :
    HasSum (fun i : Site =>
      ⟪f.val,(shiftMap v.fixed v.homogeneous i g).val⟫ -
      ⟪(reverse v.estimates f).val,(reverse v.estimates (shiftMap v.fixed v.homogeneous i g)).val⟫)
      0 := by
  let d : Fin r →₀ ℕ := Finsupp.single j 1
  let x : Reference.Action.Series (Fin r) (regular v.fixed) :=
    ofFn fun a => if a = d then g else 0
  have hd₀ : d ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  have hd : d.degree = 1 := Finsupp.degree_single _ _
  have hx₀ : term 0 x = 0 := by simp only [x,term_ofFn,ite_eq_right hd₀.symm]
  have hx : term d x = g := by simp [x]
  have hgx (a : Fin r →₀ ℕ) : gradient v.homogeneous v.estimates 0 (0 - term a x) = 0 := by
    by_cases ha : a = d
    · rw [ha,hx,zero_sub,map_neg,hg,neg_zero]
    · simp only [x,term_ofFn,ite_eq_right ha,sub_zero,map_zero]
  have hT : LocalTest.Approaches (finiteWeights v.estimates (fun a => term a x) hx₀) cubes.box (s.dynamics.T x) :=
    (s.dynamics.posterior x hx₀).approaches
  have hz (n : ℕ) :
      Insertion.read (finiteWeights v.estimates (fun _ : Fin r →₀ ℕ => 0) rfl n) (cubes.box n) f d = 0 := by
    rw [Susceptibility.finite v.estimates _ _ hd,potential_zero,covariance_zero]
  have hc := (v.screen.gradient_close v.homogeneous hx₀ rfl hgx d f).tends
  simp only [hz,Submodule.coe_zero,sub_zero] at hc
  have hy : s.dynamics.T x d f = 0 := by
    apply Subtype.ext
    exact tendsto_nhds_unique (hT d f) hc
  simpa only [hx,hy,map_zero] using Susceptibility.response v.screen v.homogeneous hT hd f

theorem silent_of_root_gradient_eq_zero (u : Fin r → ℝ)
    (hu : gradient v.homogeneous v.estimates 0 (s.potential u) = 0) : s.Silent u := by
  by_cases hr : r = 0
  · subst r
    intro z
    simp
  let j : Fin r := ⟨0,Nat.pos_of_ne_zero hr⟩
  let h := fun d => term d s.dynamics.potential
  have hT : LocalTest.Approaches (finiteWeights v.estimates h s.dynamics.initial) cubes.box
      (s.dynamics.T s.dynamics.potential) := (s.dynamics.posterior _ s.dynamics.initial).approaches
  have hs (f : regular v.fixed) :
      (∑ i, u i * average v.fixed (s.dynamics.T s.dynamics.potential (Finsupp.single i 1) f)) = 0 :=
    (Susceptibility.combined v.screen v.homogeneous hT u f).unique (response_of_zero_gradient s j hu f)
  have hdiff : Center.differential s.dynamics.Q u = 0 := by
    refine s.dynamics.law.identify s.dynamics.graph.zero s.dynamics.graph.flat u 0
      (fun f => ⟨Center.Test.green v.estimates f,?_⟩) rfl (fun f => ?_)
    · have hStart := hT.start
      rw [Evolution.potential] at hStart
      rw [hStart,Center.Test.commute]
      exact (Center.Test.poisson v.estimates).inverse f
    · simpa only [Evolution.potential,LinearMap.zero_apply,sub_zero] using (hs f).symm
  intro z
  have he := congrArg (fun (D : Dual ℝ (regular v.fixed)) => D
    ((label (hk := v.fixed)).mark z.1 z.2 (unitTest v.estimates))) hdiff
  simpa only [Center.differential_apply,Center.Test.words,Center.reading,value_embed,LinearMap.zero_apply] using he

theorem silent_of_gradient_eq_zero (u : Fin r → ℝ)
    (hu : ∀ i : Site, gradient v.homogeneous v.estimates i (s.potential u) = 0) : s.Silent u :=
  s.silent_of_root_gradient_eq_zero u (hu 0)

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

theorem direction_eq_zero_of_gradient (u : Fin r → ℝ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (he : Outer v)
    (hu : ∀ i : Site, gradient v.homogeneous v.estimates i (s.potential u) = 0) : u = 0 := by
  obtain ⟨⟨a,w,ha,hlim⟩,hn⟩ := Plane.source v.system hν hS hp hQ
  let J := Plane.Vertex.joint v.system hν hS hp hQ
  exact Plane.Vertex.detected_of_saving J s u hν hS hp hQ he
    (Plane.Vertex.saving v J hν hS hp hQ ha hlim hn (s.state_mode u)
      (Plane.Vertex.lowest s u) (s.symmetric u)) (s.silent_of_gradient_eq_zero u hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Setup
end
