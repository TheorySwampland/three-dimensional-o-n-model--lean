module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Zone.Cover
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compare a patch of arbitrary integral resolution with an exact cubic subdivision. At most a fixed number of original centers is assigned to each finer comparison cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Finset Spherical
open scoped Classical

private theorem comparable {n b : ℕ} (hb : 0 < b) (h : b ≤ n) :
    0 < n/b ∧ n ≤ 2 * (n/b*b) := by
  have hp := Nat.div_pos h hb
  have hh := Nat.mod_lt n hb
  have he := Nat.mod_add_div n b
  rw [Nat.mul_comm b] at he
  have hr := Nat.le_mul_of_pos_left b hp
  exact ⟨hp,by omega⟩

theorem patch_count (A : ℝ) :
    ∃ C ≥ (1:ℝ), ∀ n b : ℕ, 0 < b → b ≤ n → ∀ z : Atlas.Space, ∀ R : ℝ,
      R * ((n/b:ℕ):ℝ) ≤ A → ((Atlas.patch n z R).card:ℝ) ≤ C * (b:ℝ)^3 := by
  obtain ⟨M,hM⟩ := Atlas.neighbors (2+A)
  obtain ⟨K,hK⟩ := Atlas.packing 4
  refine ⟨max 1 ((M:ℝ)*K),le_max_left ..,?_⟩
  intro n b hb h z R hR
  let q := n/b
  have hn : 0 < n := hb.trans_le h
  obtain ⟨hq,hq'⟩ := comparable hb h
  have hqb : 0 < q*b := Nat.mul_pos hq hb
  have h₁ : 2/((q*b:ℕ):ℝ) ≤ 4/(n:ℝ) := by
    have ht : (n:ℝ) ≤ 2*((q*b:ℕ):ℝ) := by exact_mod_cast hq'
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hqb) (Nat.cast_pos.mpr hn)]
    linarith only [ht]
  have h₂ : 2/((q*b:ℕ):ℝ) ≤ 2/(q:ℝ) :=
    div_le_div_of_nonneg_left zero_le_two (Nat.cast_pos.mpr hq)
      (Nat.cast_le.mpr (Nat.le_mul_of_pos_right q hb))
  have h₃ : R ≤ A/(q:ℝ) := (le_div_iff₀ (Nat.cast_pos.mpr hq)).mpr hR
  let S := Atlas.patch (q*b) z ((2+A)/(q:ℝ))
  have hs : Atlas.patch n z R ⊆ S.biUnion (fun i => Atlas.patch n i.center (4/(n:ℝ))) := by
    intro x hx
    obtain ⟨i,hi⟩ := near_center hqb x.center_norm
    refine mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,
      mem_filter.mpr ⟨mem_univ _,hi.trans h₁⟩⟩
    rw [add_div]
    exact (dist_triangle _ x.center _).trans
      (add_le_add ((dist_comm ..).trans_le (hi.trans h₂)) ((mem_filter.mp hx).2.trans h₃))
  have hc := (card_le_card hs).trans
    (card_biUnion_le_card_mul S _ K (fun i _ => hK n hn i.center))
  have he : ((Atlas.patch n z R).card:ℝ) ≤ ((M:ℝ)*(b:ℝ)^3)*K := by
    exact_mod_cast hc.trans (Nat.mul_le_mul_right K (hM q hq b hb z))
  rw [mul_right_comm] at he
  exact he.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end
