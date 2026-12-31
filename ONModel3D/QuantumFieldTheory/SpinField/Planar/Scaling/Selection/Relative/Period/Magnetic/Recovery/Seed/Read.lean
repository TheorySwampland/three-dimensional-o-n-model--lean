module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Tile

/-! Finite weighted events at a translated site, measured after any number of private channel updates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap unitTest)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet)
open Module MvPowerSeries Finset Filter
open LocalTest (regular blend)
open Selection.Return.Local
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous

open Meet.Reading (project)
open StatisticalMechanics (moveIndex)
open Digit.Hole (radius)

variable {E : Type} [CommRing E] [Algebra ℝ E] {X : Finset Site}

def advanceLaw (K : Channel (width m) A) (q : Letter.Pattern A → E) (t : Letter.Pattern A) :=
  ∑ y, algebraMap ℝ E ((K.block t.1 y).mass t.2) * q ⟨K.support t.1,y⟩

def insertAt (q : Letter.Pattern A → E) (g : (↥X → A) → E)
    (y : Site) (t : Letter.Pattern A) :=
  let D := t.1 ∪ StatisticalMechanics.move y X
  sumOn q (X := D)
    (fun z => g (Meet.Reading.project (show StatisticalMechanics.move y X ⊆ D from subset_union_right) z ∘
      moveIndex y X)) t subset_union_left

variable (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] E) {q : Letter.Pattern A → E}
    (hl : ∀ t, φ (a.eval M (Letter.Center.Test.words v.estimates s.dynamics.Q t)) = q t)

include hl in
theorem measure {x : Series (Fin r) (regular v.fixed)}
    {g : (↥X → A) → MvPowerSeries (Fin r) ℝ} (hx : Written x g)
    (y : Site) (t : Letter.Pattern A) (d : ℕ) :
    φ (observe a M t (fine s y d x)) = (advanceLaw v.K)^[d] (insertAt q (φ ∘ a.eval M ∘ g) y) t := by
  induction d generalizing t with
  | zero =>
    have hi : StatisticalMechanics.move y X ⊆ t.1 ∪ StatisticalMechanics.move y X :=
      subset_union_right
    exact sampled a M φ hl ((hx.shift y).larger hi) t subset_union_left
  | succ d ih =>
    rw [fine,pow_succ',mul_apply_eq_comp,pull,map_sum,Function.iterate_succ_apply',advanceLaw]
    refine sum_congr rfl fun i _ => ?_
    rw [map_mul,c_eq_algebraMap,AlgHom.commutes,AlgHom.commutes]
    exact congrArg (_ * ·) (ih _)

variable {ι : Type} [Fintype ι]

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem next_mix (K : Channel (width m) A) (h : ι → Letter.Pattern A → E) (u : ι → E) (d : ℕ) :
    (advanceLaw K)^[d] (fun t => ∑ i, u i * h i t) = fun t => ∑ i, u i * (advanceLaw K)^[d] (h i) t := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply',ih]
    funext t
    simp only [Function.iterate_succ_apply',advanceLaw,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun z _ => mul_left_comm ..

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] [Algebra ℝ E] in
theorem insert_mix (q : Letter.Pattern A → E) (g : ι → (↥X → A) → E) (u : ι → E) (y : Site) :
    insertAt q (X := X) (fun z => ∑ i, u i * g i z) y =
      fun t => ∑ i, u i * insertAt q (g i) y t := by
  funext t
  simp only [insertAt,sumOn,sum_mul,mul_sum]
  rw [sum_comm]
  simp only [mul_assoc]

include hl in
theorem measure_mix (H : ι → Test) (g : ι → (↥X → A) → R)
    (hx : ∀ i, Written (H i) (g i)) (u : ι → E) (y : Site) (t : Letter.Pattern A) (d : ℕ) :
    (advanceLaw v.K)^[d] (insertAt q (X := X)
      (fun z => ∑ i, u i * φ (a.eval M (g i z))) y) t =
      ∑ i, u i * φ (observe a M t (fine s y d (H i))) := by
  let f (i : ι) (z : ↥X → A) := φ (a.eval M (g i z))
  rw [insert_mix q f u y,next_mix v.K (fun i => insertAt q (f i) y) u d]
  exact sum_congr rfl fun i _ => congrArg (_ * ·) (measure a M φ hl (hx i) y t d).symm

def digits (K : Channel (width m) A) (q : Letter.Pattern A → E)
    (g : (↥X → A) → E) (t : Letter.Pattern A) (i : Site) (d : ℕ) :=
  ∑ z ∈ box (radius m d), (advanceLaw K)^[d] (insertAt q g ((width m)^d • i + z)) t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
