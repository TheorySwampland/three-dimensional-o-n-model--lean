module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Degree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Compare.Angular
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Seam.Face
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Restoring the four sewn faces one bounded block at a time leaves
a uniform cost per unit of periodic length. The same bound holds on
every sufficiently fine angular grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle

open StatisticalMechanics PhaseDiagram
open Seam

open Filter
open Scaling.Equator.Loop.Time.Light.Slab
open XY.Current (internalBonds)
open scoped Topology

theorem face_piece (m L : ℕ+) (i j : Fin 2) (p : Piece m.val L.val)
    (hp : p.Vertical) (hr : 0 < p.r) (ht : 16*p.r ≤ L.val) (hs : 16*p.r ≤ m.val) :
    Network.SurgeryPiece (graph m L) (ordinary m L) (vertical (shape m) L)
      (face (shape m) L i j p) := by
  classical
  have hL : 2*(4*p.r) < L.val := by omega
  let c := Time.single L hL p.y
  let b := Band.vertical (Gluing.flat (shape m)) i j p hp hr (fun _ _ => hs)
  have h₀ : (2*((4*p.r : ℕ) : ℤ)) ≤ b.y := by
    change _ ≤ (p.x : ℤ)
    have := (hp hr).1
    omega
  have h₁ : b.y + 2*((4*p.r : ℕ) : ℤ) < m.val := by
    change (p.x : ℤ) + _ < _
    have := (hp hr).2
    omega
  have hbond := lift_bond b c (by rfl) h₀ h₁
  let index (d : LatticeBond) : Edge m L :=
    if hd : d ∈ internalBonds (box (4*p.r)) then (hbond d hd).choose
    else (b.unfolding c).index d
  have hindex (d : LatticeBond) (hd : d ∈ internalBonds (box (4*p.r))) :
      (graph m L).Joins (index d) (lift b c d.1) (lift b c (target d)) ∧
      (index d ∈ vertical (shape m) L ↔ (b.unfolding c).index d ∈ vertical (shape m) L) ∧
      (index d ∈ vertical (shape m) L → index d = (b.unfolding c).index d) := by
    rw [show index d = (hbond d hd).choose from dite_eq_left hd]
    exact (hbond d hd).choose_spec
  let u := (graph m L).chartOfJoin (lift b c) index (lift_injective b c h₀ h₁)
    (fun d hd => (hindex d hd).1)
  have hn : 0 < 4*p.r := by omega
  have hinj : Function.Injective (· + 1 : ZMod L.val → ZMod L.val) :=
    fun _ _ e => add_right_cancel e
  refine Or.inr ⟨p.r,hr,u,(b.unfolding c).chart,u.sealed_of_degree hn (degree m L),
    b.sealed c hn hinj,?_,?_,?_⟩
  · exact fun d => (hindex _ d.property).2.1
  · exact fun d => (hindex _ d.property).2.2
  intro e he
  obtain ⟨d,hd,hnear⟩ := Seam.near_vertical (Gluing.flat (shape m)) i j p hp hr
    (fun _ _ => hs) hL he
  have hcut : (b.unfolding c).index d.val ∈ vertical (shape m) L :=
    hd.symm ▸ face_subset_vertical (shape m) L i j p he
  obtain ⟨hiff,heq⟩ := (hindex _ d.property).2
  exact ⟨d,(heq (hiff.mpr hcut)).trans hd,hnear⟩

theorem pressure :
    ∃ K ≥ (0 : ℝ), ∀ {C ε : ℝ}, 0 < C → 0 < ε →
      ∀ᶠ R in Cylinder.Shape.widths, ∀ (m L : ℕ+),
        R ≤ m → m.val ≤ C*R.val → R ≤ L → L.val ≤ C*R.val →
        ∀ᶠ n in atTop,
          |Real.log ((graph m L).canonicalPartition n Finset.univ) -
            2*m.val*m.val*L.val*Flat.pressure| ≤ K*L.val + ε*R.val := by
  obtain ⟨K,hK,h⟩ := pressure_bound
  refine ⟨K,hK,?_⟩
  intro C ε hC hε
  filter_upwards [h hC (half_pos hε)] with R hR m L hm hm' hL hL'
  have h₀ := hR m L hm hm' hL hL' (face_piece m L)
  have hs : 0 < ε/2 * (R.val : ℝ) := mul_pos (half_pos hε) (Nat.cast_pos.mpr R.pos)
  have hc := (graph m L).log_canonicalPartition_tendsto Finset.univ
  filter_upwards [hc.eventually (Metric.ball_mem_nhds _ hs)] with n hn
  rw [Real.dist_eq] at hn
  exact (abs_sub_le _ _ _).trans ((add_le_add hn.le h₀).trans (by linarith))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle
end
