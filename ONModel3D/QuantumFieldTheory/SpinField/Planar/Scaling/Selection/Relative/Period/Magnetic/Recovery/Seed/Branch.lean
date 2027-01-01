module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Geometry

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Bayes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Update

/-! The one step marked cylinder law can be evaluated on any finite set containing the active children. -/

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

open Full (Child position probability)
open Report (zone site)
open Meet.Reading (project)

variable {Θ : Type} [Fintype Θ] {c l : ℝ} {K : Channel (width m) A}
    {f : Report.Fourier m A Θ Δ c} {mark : Fin 2 → A → ℝ}

def branch (m : ℕ) (l : ℝ) (i : Site) (j : Child m l) := width m • i + Full.position m l j

theorem branch_pair {i i' : Site} {j j' : Child m l} (h : branch m l i j = branch m l i' j') :
    i = i' ∧ j = j' := by
  have hx := Planar.Recovery.Layer.Band.Tree.child_mem m i (site (zone m l) j)
  have hy := Planar.Recovery.Layer.Band.Tree.child_mem m i' (site (zone m l) j')
  change branch m l i j ∈ Stress.Fixed.Construction.Mesh.Root.Block.tile 0 m i at hx
  rw [h] at hx
  have hi := Stress.Fixed.Construction.Mesh.Root.Block.tile_unique hx hy
  subst i'
  exact ⟨rfl,Full.position_inj _ _ (by unfold branch at h; exact add_left_cancel h)⟩

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem one_probability (hf : f.Realizes K mark l) (y : Site → A) (c : A) :
    (K.rule (fun j => y j.val)).mass c =
      Full.probability K c (fun j => y (Full.position m l j)) := by
  unfold Full.probability
  rw [hf.identity,hf.identity]
  refine sum_congr rfl fun θ _ => sum_congr rfl fun s _ => sum_congr rfl fun j _ => ?_
  unfold Report.observable
  refine congrArg (_ * ·) (prod_congr rfl fun i _ => ?_)
  rw [Full.fill_index]
  simp only [Full.position,Full.index_site]

def Covers (m : ℕ) (l : ℝ) (D X : Finset Site) :=
  ∀ (i : ↥D) (j : Child m l), branch m l i.val j ∈ X

def factors (K : Channel (width m) A) (t : Letter.Pattern A)
    {X : Finset Site} (h : Covers m l t.1 X) (y : ↥X → A) :=
  ∏ i : ↥t.1, Full.probability K (t.2 i) (fun j => y ⟨_,h i j⟩)

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem factor_eq (hf : f.Realizes K mark l) (t : Letter.Pattern A)
    {X : Finset Site} (h : Covers m l t.1 X) (y : Site → A) :
    (K.block t.1 ((K.support t.1).restrict y)).mass t.2 = factors K t h (X.restrict y) := by
  refine prod_congr rfl fun i _ => ?_
  exact one_probability hf (fun z => y (width m • i.val + z)) (t.2 i)

def extend {X : Finset Site} (y : ↥X → A) (i : Site) : A :=
  if h : i ∈ X then y ⟨i,h⟩ else Classical.arbitrary A

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem extend_restrict {X D : Finset Site} (h : D ⊆ X) (y : ↥X → A) :
    D.restrict (extend y) = Meet.Reading.project h y := by
  funext i
  exact dite_eq_left (h i.property)

def marks (v : Model Q Δ m A) (r : ℕ) := (LocalTest.label (hk := v.fixed)).events (Fin r)

def weightMap (v : Model Q Δ m A) (r : ℕ) (X : Finset Site) (g : (↥X → A) → ℝ) :=
  ∑ y, (C (g y) : MvPowerSeries (Fin r) ℝ) • (marks v r).mark X y

theorem on_atom {D X : Finset Site} (h : D ⊆ X) (g : (↥D → A) → ℝ)
    (y : ↥X → A) (x : Test) :
    weightMap v r D g ((marks v r).mark X y x) =
      (C (g (Meet.Reading.project h y)) : R) • (marks v r).mark X y x := by
  rw [weightMap,LinearMap.sum_apply,sum_eq_single_of_mem (Meet.Reading.project h y) (mem_univ _)]
  · rw [LinearMap.smul_apply,(marks v r).nested h,ite_eq_left rfl]
  intro z _ hz
  rw [LinearMap.smul_apply,(marks v r).nested h,ite_eq_right (Ne.symm hz),smul_zero]

theorem active_map (hf : f.Realizes K mark l) (t : Letter.Pattern A)
    {X : Finset Site} (h : Covers m l t.1 X) :
    (marks v r).pull K t.1 t.2 = weightMap v r X (factors K t h) := by
  let D := K.support t.1
  refine (marks v r).by_atoms (D ∪ X) _ _ fun y x => ?_
  change weightMap v r D (fun w => (K.block t.1 w).mass t.2) _ = _
  rw [on_atom subset_union_left,on_atom subset_union_right]
  have he := factor_eq hf t h (extend y)
  rw [extend_restrict (show K.support t.1 ⊆ D ∪ X from subset_union_left),
    extend_restrict subset_union_right] at he
  rw [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
