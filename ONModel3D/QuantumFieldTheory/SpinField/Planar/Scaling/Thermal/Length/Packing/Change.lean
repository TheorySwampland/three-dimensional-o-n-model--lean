module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Packing.Cost

/-! The scale change for the density-normalized cost. The geometric
factor is linear in the smaller radius divided by the larger one.
No growth or regularity assumption on an intermediate radius is used. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Packing

open Critical StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)

variable {β A B : ℝ} {N L i j n : ℕ} {hb : β ∈ Set.Ioc 0 betaChi}

theorem large (hb : β ∈ Set.Ioc 0 betaChi) (j : ℕ) :
    ((box (3*2^j)).card:ℝ) * density β j ≤ 343 * X β (2^j) := by
  have hs : 1 ≤ (2:ℕ)^j := one_le_pow₀ one_le_two
  have hu : (box (3*2^j)).card ≤ 343 * ((2:ℕ)^j)^3 := by
    rw [Pressure.box_card,show (343:ℕ) = 7^3 by decide,← mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  have hc : ((box (3*2^j)).card:ℝ) ≤ 343 * (↑(2^j : ℕ) : ℝ)^3 := by exact_mod_cast hu
  refine (mul_le_mul_of_nonneg_right hc (density_pos hb j).le).trans_eq ?_
  change _ * (X β (2^j) / (↑(2^j : ℕ) : ℝ)^3) = _
  field_simp

theorem small (hb : β ∈ Set.Ioc 0 betaChi) (i : ℕ) :
    X β (2^i) ≤ ((box (2^i)).card:ℝ) * density β i := by
  have hc : (↑(2^i : ℕ) : ℝ)^3 ≤ ((box (2^i)).card:ℝ) := by exact_mod_cast cube_le_card_box _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (density_pos hb i).le)
  change _ ≤ _ * (X β (2^i) / (↑(2^i : ℕ) : ℝ)^3)
  field_simp
  exact le_rfl

theorem Cost.change (h : Cost hb A N L i) (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 4 ≤ L)
    (hn : 1 ≤ n) (ht : n*(4*2^i) ≤ 2^j)
    (hu : 343 * A * X β (2^j) ≤ B * n * X β (2^i)) : Cost hb B N L j := by
  have hi := density_pos hb i
  have hj := density_pos hb j
  have hgi : 0 < g β i := free_axial_pos hb.1 _
  have hgj : 0 < g β j := free_axial_pos hb.1 _
  have hsize : A * (((box (3*2^j)).card:ℝ) * density β j) ≤
      B * n * (((box (2^i)).card:ℝ) * density β i) :=
    (mul_le_mul_of_nonneg_left (large hb j) hA).trans
      (le_trans (le_of_eq (by ring)) (hu.trans
        (mul_le_mul_of_nonneg_left (small hb i) (by positivity))))
  refine transfer (hb := hb.1) h (by positivity) hL hn ht ?_
  field_simp
  linarith only [hsize]

theorem Cost.step (h : Cost hb A N L i) (hA : 0 ≤ A) (hL : 4 ≤ L) (hij : i+2 ≤ j) :
    Cost hb (1372 * A * ((2:ℝ)^i / 2^j) * (X β (2^j) / X β (2^i))) N L j := by
  have hi := positive hb (2^i)
  have hj := positive hb (2^j)
  let n := (2:ℕ)^(j-(i+2))
  have he : n*(4*2^i) = 2^j := by
    unfold n
    rw [show (4:ℕ) = 2^2 by decide,← pow_add,← pow_add,add_comm 2 i,Nat.sub_add_cancel hij]
  refine h.change hA (by positivity) hL (show 1 ≤ n from one_le_pow₀ one_le_two) he.le ?_
  have hr : (n:ℝ)*(4*2^i) = 2^j := by exact_mod_cast he
  apply le_of_eq
  field_simp
  linarith only [congrArg (fun x => x * A) hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Packing
