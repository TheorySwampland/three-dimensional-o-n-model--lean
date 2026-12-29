module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Seam.Restore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The two temporal double covers differ by a sublinear error on
comparable rectangular pieces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Seam

open Filter StatisticalMechanics PhaseDiagram

variable {I : Type} [Fintype I] [DecidableEq I]

theorem temporal_compare (h : Current.BoundedTwist) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ R in Cylinder.Shape.widths, ∀ (D : Shape I) (L : ℕ+) (s : Gluing D),
      R ≤ L → (∀ i j, R ≤ D i j) → (∀ i j, (D i j).val ≤ C*R.val) →
      let G := period (Clock.next L false) (s.step 0) (s.step 1)
      let H := period (Clock.next L true) (s.step 0) (s.step 1)
      (∀ (b : Bool) (i : I) (p : Piece (D i 0).val (D i 1).val),
        p.Temporal → 0 < p.r → 16*p.r ≤ L.val → (∀ k l, 16*p.r ≤ (D k l).val) →
        Network.SurgeryPiece G H (temporal D L) (panel D L b i p)) →
      |G.value Finset.univ-H.value Finset.univ| ≤ ε*R.val := by
  classical
  obtain ⟨K,hK,hrestore⟩ := Network.surgery h
  let J := Bool × I
  let m : ℝ := Fintype.card J
  let δ := ε/(m+1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hmδ : m*δ ≤ ε := by
    dsimp only [δ]
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < m+1)]
    nlinarith only [hε]
  filter_upwards [temporal_cover_surgery hC hK hδ,eventually_scale_bounds] with R hcover hscale
  intro D L s hL hD hD' G H hp
  have hfam (j : J) := hcover _ _ (hD j.2 0) (hD j.2 1) (hD' j.2 0) (hD' j.2 1)
  choose P hP hgood hcard using hfam
  let J' := Σ j : J, ↥(P j)
  let F (x : J') := panel D L x.1.1 x.1.2 x.2.val
  have hc : |G.value Finset.univ-H.value Finset.univ| ≤ (Fintype.card J' : ℝ)*K := by
    refine hrestore G H (temporal D L) F (temporal_off_cut L s)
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Seam
end
