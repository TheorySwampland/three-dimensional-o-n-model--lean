module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Antipodal

/-! Invert and then dilate a reflected pair and its two spectators.
The four magnetic weights of inversion cancel exactly. This puts the
shrinking pair first without reordering the labelled magnetic kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Fixed Geometry
open scoped Topology

namespace Shear

variable {P : Four} {Δ h : ℝ}

theorem distinct {x y : Point 2} (hx : x ≠ 0) (hy : y ≠ 0) (hd : radius x ≠ radius y) :
    Function.Injective ![x, -x, y, -y] := by
  have hx' : x ≠ -x := fun he => hx (neg_eq_self.mp he.symm)
  have hy' : y ≠ -y := fun he => hy (neg_eq_self.mp he.symm)
  have hxy : x ≠ y := fun he => hd (congrArg radius he)
  have hxyn : x ≠ -y := fun he => hd ((congrArg radius he).trans (radius_neg y))
  have hxny : -x ≠ y := fun he => hxyn (by rw [← he, neg_neg])
  have hxnyn : -x ≠ -y := fun he => hxy (neg_injective he)
  simp only [Function.injective_iff_pairwise_ne, Pairwise, Function.onFun, Fin.forall_fin_succ]
  simp [hx', hy', hxy, hxyn, hxny, hxnyn, hx'.symm, hy'.symm, hxy.symm, hxyn.symm,
    hxny.symm, hxnyn.symm]

theorem radius_pair {r : ℝ} (hr : 0 < r) (s : Bool) :
    radius (r • unitDiagonal s) = r := by
  rw [radius_smul hr.le, unit_radius, mul_one]

private theorem invert_pair {r : ℝ} (hr : 0 < r) (s : Bool) :
    (radius (r • unitDiagonal s) ^ 2)⁻¹ • (r • unitDiagonal s) = r⁻¹ • unitDiagonal s := by
  rw [radius_pair hr, smul_smul, show (r ^ 2)⁻¹ * r = r⁻¹ by field_simp]

private theorem invert_four (hK : ConformalFour P Δ) (hh : 0 < h) (h1 : h < 1)
    (s t : Bool) (l : Fin 4 → Fin 2) :
    P l ![h • unitDiagonal s, -(h • unitDiagonal s),
      h⁻¹ • unitDiagonal t, -(h⁻¹ • unitDiagonal t)] =
    P l ![h⁻¹ • unitDiagonal s, -(h⁻¹ • unitDiagonal s),
      h • unitDiagonal t, -(h • unitDiagonal t)] := by
  have hi := inv_pos.mpr hh
  have hx := smul_ne_zero hi.ne' (unit_ne_zero s)
  have hy := smul_ne_zero hh.ne' (unit_ne_zero t)
  have ha := distinct hx hy (by
    rw [radius_pair hi, radius_pair hh]
    exact (h1.trans ((one_lt_inv₀ hh).mpr h1)).ne')
  have hw := (hK l _ ha).2 (by
    intro i
    fin_cases i
    · exact hx
    · exact neg_ne_zero.mpr hx
    · exact hy
    · exact neg_ne_zero.mpr hy)
  have he : (fun i : Fin 4 => (radius (![h⁻¹ • unitDiagonal s, -(h⁻¹ • unitDiagonal s),
      h • unitDiagonal t, -(h • unitDiagonal t)] i) ^ 2)⁻¹ •
      ![h⁻¹ • unitDiagonal s, -(h⁻¹ • unitDiagonal s),
        h • unitDiagonal t, -(h • unitDiagonal t)] i) =
      ![h • unitDiagonal s, -(h • unitDiagonal s),
        h⁻¹ • unitDiagonal t, -(h⁻¹ • unitDiagonal t)] := by
    funext i
    fin_cases i <;> simp [radius_neg, smul_neg, invert_pair hh, invert_pair hi]
  rw [show Critical.Interaction.radius = (radius : Point 2 → ℝ) from rfl, he,
    Fin.prod_univ_four] at hw
  have hn := (Real.rpow_pos_of_pos hh (2 * Δ)).ne'
  simp [radius_neg, radius_pair hh, radius_pair hi, Real.inv_rpow hh.le] at hw
  refine hw.trans ?_
  rw [mul_assoc _ (h ^ (2 * Δ))⁻¹ (h ^ (2 * Δ)), inv_mul_cancel₀ hn, mul_one, inv_mul_cancel₀ hn, one_mul]

/-- After inversion and dilation the variable pair has radius h². -/
theorem scaled_four (hK : ConformalFour P Δ) (hh : 0 < h) (h1 : h < 1)
    (s t : Bool) (l : Fin 4 → Fin 2) :
    P l ![h ^ 2 • unitDiagonal s, -(h ^ 2 • unitDiagonal s),
      unitDiagonal t, -unitDiagonal t] =
      h ^ (-4 * Δ) * P l ![h⁻¹ • unitDiagonal s, -(h⁻¹ • unitDiagonal s),
        h • unitDiagonal t, -(h • unitDiagonal t)] := by
  have hi := inv_pos.mpr hh
  have hx := smul_ne_zero hh.ne' (unit_ne_zero s)
  have hy := smul_ne_zero hi.ne' (unit_ne_zero t)
  have ha := distinct hx hy (by
    rw [radius_pair hh, radius_pair hi]
    exact (h1.trans ((one_lt_inv₀ hh).mpr h1)).ne)
  have hw := (hK l _ ha).1 1 0 h (by simp) hh
  rw [invert_four hK hh h1] at hw
  refine Eq.trans (congrArg (P l) ?_) hw
  funext i
  fin_cases i <;> simp [smul_smul, smul_neg, mul_inv_cancel₀ hh.ne', pow_two]

theorem scaled_distinct (hh : 0 < h) (h1 : h < 1) (s t : Bool) :
    Function.Injective ![h ^ 2 • unitDiagonal s, -(h ^ 2 • unitDiagonal s),
      unitDiagonal t, -unitDiagonal t] := by
  have hh2 := pow_pos hh 2
  apply distinct (smul_ne_zero hh2.ne' (unit_ne_zero s)) (unit_ne_zero t)
  rw [radius_pair hh2, unit_radius]
  exact (pow_lt_one₀ hh.le h1 (by decide : (2 : ℕ) ≠ 0)).ne

end Shear

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
