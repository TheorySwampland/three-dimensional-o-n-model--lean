module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Periodic.Surgery
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Seam.Restore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Common covers of the two spatial cuts and the temporal cut control
every temperature with the same constants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Periodic

open Filter StatisticalMechanics PhaseDiagram
open Planar.Recovery.Plane.Pressure.Thermal
open Planar.Recovery.Plane.Pressure.Thermal.Seam

variable {I : Type} [Fintype I] [DecidableEq I]

/-- At comparable widths the error of changing the spatial gluing is
at most a fixed multiple of the temporal period plus a sublinear error. -/
theorem spatial_compare (h : Current.BoundedTwist) :
    ∃ K₀ ≥ (0:ℝ), ∀ {C ε : ℝ}, 0 ≤ C → 0 < ε →
      ∀ᶠ R in Cylinder.Shape.widths, ∀ (β : Length.Band) (D : Shape I) (L : ℕ+) (s : Gluing D),
        R ≤ L → L.val ≤ C*R.val → (∀ i j, R ≤ D i j) →
        (∀ i j, (D i j).val ≤ C*R.val) →
        let G := period (fun z : ZMod L.val => z+1) (s.step 0) (s.step 1)
        let H := period (fun z : ZMod L.val => z+1) ((Gluing.flat D).step 0) ((Gluing.flat D).step 1)
        (∀ (i : I) (j : Fin 2) (p : Piece (D i (other j)).val L.val),
          p.Vertical → 0 < p.r → 16*p.r ≤ L.val → (∀ k l, 16*p.r ≤ (D k l).val) →
          Network.SurgeryPiece G H (vertical D L) (face D L i j p)) →
        |value β G Finset.univ-value β H Finset.univ| ≤ K₀*L.val+ε*R.val := by
  classical
  obtain ⟨K,hK,hrestore⟩ := surgery h
  let J := I × Fin 2
  let m : ℝ := Fintype.card J
  refine ⟨m*(4096*K),by positivity,?_⟩
  intro C ε hC hε
  let δ := ε/(m+1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hmδ : m*δ ≤ ε := by
    dsimp only [δ]
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < m+1)]
    nlinarith only [hε]
  filter_upwards [vertical_cover_surgery hC hK hδ,eventually_scale_bounds] with R hcover hscale
  intro β D L s hL hL' hD hD' G H hp
  have hfam (j : J) := hcover _ L.val (hD j.1 (other j.2)) hL
    (hD' j.1 (other j.2)) hL'
  choose P hP hgood hcard using hfam
  let J' := Σ j : J, ↥(P j)
  let F (x : J') := face D L x.1.1 x.1.2 x.2.val
  have hc : |value β G Finset.univ-value β H Finset.univ| ≤ (Fintype.card J' : ℝ)*K := by
    refine hrestore β G H (vertical D L) F (spatial_off_cut L s)
      (fun x => face_subset_vertical D L x.1.1 x.1.2 x.2.val) ?_ ?_
    · intro e he
      obtain ⟨j,hj,he'⟩ := mem_vertical.mp he
      let i := e.1.2.tile
      have hx : (e.1.2.coord (other j)).toNat < (D i (other j)).val := by
        have h := (e.1.2.valid (other j)).2
        change e.1.2.coord (other j) < ((D i (other j)).val : ℤ) at h
        exact Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg (e.1.2.valid (other j)).1]; exact h)
      obtain ⟨p,hp',hxy⟩ := hP (i,j) _ hx _ (ZMod.val_lt _)
      exact ⟨⟨(i,j),⟨p,hp'⟩⟩,mem_face.mpr ⟨hj,rfl,he',hxy⟩⟩
    · intro x
      let p := x.2.val
      by_cases hr : p.r = 0
      · exact Or.inl (face_card_zero hr)
      obtain ⟨hrad,hvalid⟩ := hgood x.1 p x.2.property
      have hR : 16*p.r ≤ R.val := (Nat.mul_le_mul_left _ hrad).trans hscale.1
      exact hp x.1.1 x.1.2 p hvalid (Nat.pos_of_ne_zero hr) (hR.trans hL)
        (fun k l => hR.trans (hD k l))
  calc
    _ ≤ m*(4096*K*L.val+δ*R.val) := hc.trans (cover_card_cost P K _ hcard)
    _ = (m*(4096*K))*L.val+(m*δ)*R.val := by ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hmδ (Nat.cast_nonneg _))

theorem temporal_compare (h : Current.BoundedTwist) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ R in Cylinder.Shape.widths, ∀ (β : Length.Band) (D : Shape I) (L : ℕ+) (s : Gluing D),
      R ≤ L → (∀ i j, R ≤ D i j) → (∀ i j, (D i j).val ≤ C*R.val) →
      let G := period (Clock.next L false) (s.step 0) (s.step 1)
      let H := period (Clock.next L true) (s.step 0) (s.step 1)
      (∀ (b : Bool) (i : I) (p : Piece (D i 0).val (D i 1).val),
        p.Temporal → 0 < p.r → 16*p.r ≤ L.val → (∀ k l, 16*p.r ≤ (D k l).val) →
        Network.SurgeryPiece G H (temporal D L) (panel D L b i p)) →
      |value β G Finset.univ-value β H Finset.univ| ≤ ε*R.val := by
  classical
  obtain ⟨K,hK,hrestore⟩ := surgery h
  let J := Bool × I
  let m : ℝ := Fintype.card J
  let δ := ε/(m+1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hmδ : m*δ ≤ ε := by
    dsimp only [δ]
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < m+1)]
    nlinarith only [hε]
  filter_upwards [temporal_cover_surgery hC hK hδ,eventually_scale_bounds] with R hcover hscale
  intro β D L s hL hD hD' G H hp
  have hfam (j : J) := hcover _ _ (hD j.2 0) (hD j.2 1) (hD' j.2 0) (hD' j.2 1)
  choose P hP hgood hcard using hfam
  let J' := Σ j : J, ↥(P j)
  let F (x : J') := panel D L x.1.1 x.1.2 x.2.val
  have hc : |value β G Finset.univ-value β H Finset.univ| ≤ (Fintype.card J' : ℝ)*K := by
    refine hrestore β G H (temporal D L) F (temporal_off_cut L s)
      (fun x => panel_subset_temporal D L x.1.1 x.1.2 x.2.val) ?_ ?_
    · intro e he
      obtain ⟨heJ,heEnd⟩ := mem_temporal.mp he
      let i := e.1.2.tile
      have hx (j : Fin 2) : (e.1.2.coord j).toNat < (D i j).val := by
        have h := (e.1.2.valid j).2
        change e.1.2.coord j < ((D i j).val : ℤ) at h
        exact Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg (e.1.2.valid j).1]; exact h)
      obtain ⟨p,hp',hxy⟩ := hP (e.1.1.1,i) _ (hx 0) _ (hx 1)
      exact ⟨⟨(e.1.1.1,i),⟨p,hp'⟩⟩,mem_panel.mpr ⟨heJ,heEnd,rfl,rfl,hxy⟩⟩
    · intro x
      let p := x.2.val
      by_cases hr : p.r = 0
      · exact Or.inl (panel_card_zero hr)
      obtain ⟨hrad,hvalid⟩ := hgood x.1 p x.2.property
      have hR : 16*p.r ≤ R.val := (Nat.mul_le_mul_left _ hrad).trans hscale.1
      exact hp x.1.1 x.1.2 p hvalid (Nat.pos_of_ne_zero hr) (hR.trans hL)
        (fun k l => hR.trans (hD k l))
  calc
    _ ≤ m*(δ*R.val) := hc.trans (cover_card_cost P K _ hcard)
    _ = (m*δ)*R.val := (mul_assoc m δ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hmδ (Nat.cast_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Periodic
end
