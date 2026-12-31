module

public import ONModel3D.StatisticalMechanics.Cylinder.Spread.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Spread.Source
public import ONModel3D.StatisticalMechanics.Cylinder.Spread.Dual
import Mathlib.Tactic

/-! Periodic flows for a translated union and for an ordinary cube.
The equality against every test expresses the prescribed divergence. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spread

open Finset PhaseDiagram
open High (Torus)
open Selected (Size)
open Posterior (place)

/-- Any subset satisfying the same row bound admits the same energy estimate. -/
theorem flow (P : ℕ) :
    ∃ C > (0:ℝ), ∀ {L a b d : ℕ+}, Size P L a b d → ∀ {r : ℕ} {U : Finset Site},
    U ⊆ box L.val → Set.InjOn (High.box a b d) (U : Set Site) →
    (∀ u ∈ U, (∑ v ∈ U, (1 + dist u v)⁻¹) ≤ Scalar.spreadEnergy * (r:ℝ)^2) →
    ∀ x : Torus a b d,
    let S := U.image (place x (High.box a b d))
    ∃ g : Torus a b d × Fin 3 → ℝ, (∑ e, g e ^ 2) ≤ C * (r:ℝ)^2 * S.card ∧
      ∀ F : Torus a b d → ℝ,
        (∑ e, g e * (F e.1 - F (FixedCenter.Large.target (High.box a b d) e))) =
          (∑ y ∈ S, F y) - S.card * ((∑ y, F y) / Fintype.card (Torus a b d)) := by
  obtain ⟨C,hC,h⟩ := source P
  refine ⟨C,hC,?_⟩
  intro L a b d hs r U hU hi hr x S
  have hinj : Set.InjOn (place x (High.box a b d)) (U : Set Site) :=
    fun _ hu _ hv he => hi hu hv (add_left_cancel he)
  refine edge_flow S Prod.fst (FixedCenter.Large.target (High.box a b d)) fun F => ?_
  rw [show S = _ from rfl,sum_image hinj,card_image_of_injOn hinj]
  exact h hs hU hr x F

private theorem local_row {n : ℕ} (hn : 1 ≤ n) :
    Typical.cube n ⊆ box n ∧ ∀ u ∈ Typical.cube n,
      (∑ v ∈ Typical.cube n, (1 + dist u v)⁻¹) ≤ Scalar.spreadEnergy * (n:ℝ)^2 := by
  have hb : Typical.cube n ⊆ box n := by
    intro u hu
    rw [Pressure.box_mem_iff]
    intro j
    have := Typical.mem_cube.mp hu j
    omega
  refine ⟨hb,fun u hu => ?_⟩
  have hs := Scalar.SpreadAt.leaf (p := 0) (c := 0) hn (by simp)
  have he : Scalar.cells n {0} = box n := by
    ext v
    simp [Scalar.cells,Scalar.mem_cell_iff,QuantumFieldTheory.SpinField.Critical.mem_box_norm]
  have hr := hs.subfamily (D := {0}) (Subset.refl _) (u := u) (by rw [he]; exact hb hu)
  rw [he] at hr
  exact (sum_le_sum_of_subset_of_nonneg hb (fun _ _ _ =>
    inv_nonneg.mpr (add_nonneg zero_le_one dist_nonneg))).trans hr

theorem cube (P : ℕ) :
    ∃ C > (0:ℝ), ∀ {L a b d : ℕ+}, Size P L a b d → ∀ {n : ℕ}, 1 ≤ n → n ≤ L.val →
    ∃ g : Torus a b d × Fin 3 → ℝ, (∑ e, g e ^ 2) ≤ C * (n:ℝ)^5 ∧
      ∀ F : Torus a b d → ℝ,
        (∑ e, g e * (F e.1 - F (FixedCenter.Large.target (High.box a b d) e))) =
          (∑ y ∈ (Typical.cube n).image (High.box a b d), F y) -
            (n:ℝ)^3 * ((∑ y, F y) / Fintype.card (Torus a b d)) := by
  obtain ⟨C,hC,h⟩ := flow P
  refine ⟨C,hC,?_⟩
  intro L a b d hs n hn hL
  obtain ⟨hb,hr⟩ := local_row hn
  have hU : Typical.cube n ⊆ box L.val := fun _ hu =>
    QuantumFieldTheory.SpinField.Critical.mem_box_norm.mpr
      ((QuantumFieldTheory.SpinField.Critical.mem_box_norm.mp (hb hu)).trans (Nat.cast_le.mpr hL))
  have hi := Selected.cube_inj hs hL
  have hh := h hs hU hi hr 0
  have he : place 0 (High.box a b d) = ⇑(High.box a b d) := funext fun _ => zero_add _
  simp only [he,card_image_of_injOn hi,Typical.cube_card,Nat.cast_pow] at hh
  obtain ⟨g,hg,heq⟩ := hh
  exact ⟨g,hg.trans_eq (by ring),heq⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spread
