module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density.Green

/-! The true stationary law has a first moment estimate at every
formal order. Propagation of lower coefficients and inversion of the
centered operator preserve the same subspace of linear functionals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density

open Reference Meet.Reading
open Meet.Reading.Orbit hiding weight
open Meet.Reading.Orbit renaming weight → stageWeight
open MeasureTheory Filter Finset
open LocalTest (regular regular_moment times)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Local.Control renaming Bound → RegularBound
open Insertion (moment moment_nonneg moment_zero moment_add moment_product moment_step)
open scoped Classical Topology ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
open Reference.Action Reference.Action.Series
open Meet.Restart.Layer (average unitTest)
open MvPowerSeries Module

def space (hk : K.push q = q) : Submodule ℝ (Dual ℝ (regular hk)) where
  carrier := {L | Trade (fun _ x => ‖L x‖)}
  zero_mem' := Trade.zero.mono fun _ _ => by simp
  add_mem' := by
    intro f g hf hg
    exact (Trade.add hf hg).mono fun _ x => norm_add_le _ _
  smul_mem' := by
    intro c f hf
    exact (Trade.scale hf (norm_nonneg c)).mono fun _ x => (norm_smul c (f x)).le

theorem through {L : Dual ℝ (regular hk)} {T : Module.End ℝ (regular hk)}
    (h : Admissible T) (hf : L ∈ space hk) : Dual.transpose T L ∈ space hk :=
  h.comp (f := fun x => ‖L x‖) hf

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {F : ι → MvPowerSeries ι ℝ} {T : (ι →₀ ℕ) → Module.End ℝ (regular hk)}
    {R : Series ι (Dual ℝ (regular hk))}

theorem lower (hT : ∀ d, Admissible (T d))
    (hz : ∀ i, constantCoeff (F i) = 0) (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0)
    (d : ι →₀ ℕ) (ih : ∀ c : ι →₀ ℕ, c.degree < d.degree → term c R ∈ space hk) :
    term d (Letter.Center.higher F (fun j => Dual.transpose (T j)) R) ∈ space hk := by
  let Q : Series ι (Dual ℝ (regular hk)) :=
    ofFn fun c => if c.degree < d.degree then term c R else 0
  have hs : Letter.Center.Same d.degree R Q := by
    intro c hc
    simp only [Q,term_ofFn,ite_eq_left hc]
  rw [Letter.Center.higher_gain hz hd (fun j => Dual.transpose (T j)) hs d
    (Nat.lt_succ_self _)]
  have hQ (c) : term c Q ∈ space hk := by
    rw [show Q = _ from (rfl : Q = ofFn fun c => if c.degree < d.degree then term c R else 0),
      term_ofFn]
    split
    · exact ih c ‹_›
    exact (space hk).zero_mem
  have hc (c) : term c (change (Letter.step F) Q) ∈ space hk := by
    simp only [Series.change,AddMonoidHom.coe_mk,ZeroHom.coe_mk,term_ofFn]
    exact Submodule.sum_mem _ fun e _ => (space hk).smul_mem _ (hQ e)
  change term d (lift (fun j => Dual.transpose (T j)) (change (Letter.step F) Q) -
    linear (Dual.transpose (T 0)) Q) ∈ space hk
  rw [map_sub,lift_term,term_linear]
  exact (space hk).sub_mem (Submodule.sum_mem _ fun e _ =>
    through (hT e.1) (hc e.2)) (through (hT 0) (hQ d))

theorem law {e : Estimates hk} (hT : ∀ d, Admissible (T d))
    (h₀ : T 0 = LocalTest.reverse e)
    (hz : ∀ i, constantCoeff (F i) = 0) (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0)
    (h : Letter.Center.Law F T (average hk) (unitTest e) R) (d : ι →₀ ℕ) :
    term d R ∈ space hk := by
  have hw : WellFounded (fun a b : ι →₀ ℕ => a.degree < b.degree) :=
    (measure fun a : ι →₀ ℕ => a.degree).wf
  refine hw.induction (C := fun j => term j R ∈ space hk) d ?_
  intro j ih
  have he : term j R = term j R (unitTest e) • average hk +
      Dual.transpose (Letter.Center.Test.green e)
        (term j (Letter.Center.higher F (fun k => Dual.transpose (T k)) R)) := by
    exact LinearMap.ext fun x => Letter.Period.Local.Control.poisson h h₀ j x
  rw [he]
  have ha : average hk ∈ space hk :=
    Trade.initial.mono fun _ x => law_le x
  exact (space hk).add_mem ((space hk).smul_mem _ ha)
    (through (green_admissible e) (lower hT hz hd j ih))

open Critical Letter.Packet.Field

theorem coefficient {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A} {r : ℕ}
    (s : Low.Setup v r) (d : Fin r →₀ ℕ) :
    term d s.dynamics.Q ∈ space v.fixed := by
  have h := s.dynamics.posterior _ s.dynamics.initial
  exact law (admissible v.homogeneous v.screen h) h.approaches.start
    s.dynamics.graph.zero s.dynamics.graph.flat s.dynamics.law d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density
end
