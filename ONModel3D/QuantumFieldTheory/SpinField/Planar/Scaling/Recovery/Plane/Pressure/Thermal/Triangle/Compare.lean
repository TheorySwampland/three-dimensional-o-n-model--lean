module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Seam.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Matrix.Flat.Pressure
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Matrix.Clock.Network
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare the doubled triangle with two ordinary square tori using
the same cover of the spatial cut on each tile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle

open Filter StatisticalMechanics
open Scaling.Equator.Loop.Time.Light.Slab
open Seam

theorem spatial_compare :
    ∃ K ≥ (0 : ℝ), ∀ {C ε : ℝ}, 0 ≤ C → 0 < ε →
      ∀ᶠ R in Cylinder.Shape.widths, ∀ (m L : ℕ+),
        R ≤ m → m.val ≤ C*R.val → R ≤ L → L.val ≤ C*R.val →
        ∀ G : Network (Point m L) (Edge m L),
        (∀ e ∉ vertical (shape m) L,
          G.start e = (ordinary m L).start e ∧ G.stop e = (ordinary m L).stop e) →
        (∀ (i j : Fin 2) (p : Piece m.val L.val), p.Vertical → 0 < p.r →
          16*p.r ≤ L.val → 16*p.r ≤ m.val →
          Network.SurgeryPiece G (ordinary m L) (vertical (shape m) L) (face (shape m) L i j p)) →
        |G.value Finset.univ - (ordinary m L).value Finset.univ| ≤ K*L.val + ε*R.val := by
  classical
  obtain ⟨K,hK,hrestore⟩ := Network.surgery Current.bounded_twist
  refine ⟨4*(4096*K),by positivity,?_⟩
  intro C ε hC hε
  filter_upwards [vertical_cover_surgery hC hK (show 0 < ε/4 by positivity),
    eventually_scale_bounds] with R hcover hscale
  intro m L hm hm' hL hL' G hoff hp
  obtain ⟨P,hP,hgood,hcard⟩ := hcover m.val L.val hm hL hm' hL'
  let J := (Fin 2 × Fin 2) × ↥P
  let F (x : J) := face (shape m) L x.1.1 x.1.2 x.2.val
  have hc : |G.value Finset.univ - (ordinary m L).value Finset.univ| ≤ (Fintype.card J : ℝ)*K := by
    refine hrestore G (ordinary m L) (vertical (shape m) L) F hoff
      (fun x => face_subset_vertical (shape m) L x.1.1 x.1.2 x.2.val) ?_ ?_
    · intro e he
      obtain ⟨j,hj,hend⟩ := mem_vertical.mp he
      have hx : (e.1.2.coord (other j)).toNat < m.val := by
        have h := (e.1.2.valid (other j)).2
        change e.1.2.coord (other j) < (m.val : ℤ) at h
        exact Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg (e.1.2.valid (other j)).1]; exact h)
      obtain ⟨p,hp',hxy⟩ := hP _ hx _ (ZMod.val_lt _)
      exact ⟨⟨(e.1.2.tile,j),⟨p,hp'⟩⟩,mem_face.mpr ⟨hj,rfl,hend,hxy⟩⟩
    · intro x
      by_cases hr : x.2.val.r = 0
      · exact Or.inl (face_card_zero hr)
      obtain ⟨hrad,hvalid⟩ := hgood x.2.val x.2.property
      have hR : 16*x.2.val.r ≤ R.val := (Nat.mul_le_mul_left _ hrad).trans hscale.1
      exact hp x.1.1 x.1.2 x.2.val hvalid (Nat.pos_of_ne_zero hr) (hR.trans hL) (hR.trans hm)
  have hJ : (Fintype.card J : ℝ) = 4*(P.card : ℝ) := by
    simp [J,Fintype.card_prod,Nat.cast_mul]
  refine hc.trans ?_
  rw [hJ,mul_assoc]
  calc
    _ ≤ 4*(4096*K*L.val + ε/4*R.val) := mul_le_mul_of_nonneg_left hcard (by positivity)
    _ = _ := by ring

theorem pressure_bound :
    ∃ K ≥ (0 : ℝ), ∀ {C ε : ℝ}, 0 < C → 0 < ε →
      ∀ᶠ R in Cylinder.Shape.widths, ∀ (m L : ℕ+),
        R ≤ m → m.val ≤ C*R.val → R ≤ L → L.val ≤ C*R.val →
        (∀ (i j : Fin 2) (p : Piece m.val L.val), p.Vertical → 0 < p.r →
          16*p.r ≤ L.val → 16*p.r ≤ m.val →
          Network.SurgeryPiece (graph m L) (ordinary m L) (vertical (shape m) L) (face (shape m) L i j p)) →
        |(graph m L).value Finset.univ - 2*m.val*m.val*L.val*Flat.pressure| ≤ K*L.val + ε*R.val := by
  obtain ⟨K,hK,hS⟩ := spatial_compare
  refine ⟨K,hK,?_⟩
  intro C ε hC hε
  filter_upwards [hS hC.le (half_pos hε),
    Matrix.flat_pressure_bound (I := Fin 2) (show 0 < ε/4 by positivity) hC] with R hS hF
  intro m L hm hm' hL hL' hp
  have hs := hS m L hm hm' hL hL' (graph m L) off_cut hp
  have hf := hF (shape m) L hL hL' (fun _ _ => hm) (fun _ _ => hm')
  have hcell : (Fintype.card (Cell (shape m)) : ℝ) = 2*m.val*m.val := by
    rw [Matrix.card_cells,Fin.sum_univ_two]
    simp only [shape,Nat.cast_add,Nat.cast_mul]
    ring
  rw [← Matrix.period_eq_network,hcell,Fintype.card_fin] at hf
  change |(ordinary m L).value Finset.univ - 2*m.val*m.val*L.val*Flat.pressure| ≤
    (2:ℝ)*(ε/4)*R.val at hf
  refine (abs_sub_le _ _ _).trans ((add_le_add hs hf).trans ?_)
  ring_nf
  exact le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle
end
