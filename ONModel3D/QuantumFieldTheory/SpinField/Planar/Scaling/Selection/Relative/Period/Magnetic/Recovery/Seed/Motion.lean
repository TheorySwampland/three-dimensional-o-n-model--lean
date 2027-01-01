module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Slide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Aperture

/-! Uniform cost of a difference of translated columns and the choice of displacement in the small cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open Recovery.Local (Window Margin)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q v s b : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a c : Spacing}


open Flow.Slot (scale scale_le_one Room)
open Recovery.Local (tariff tariff_pos)
open Recovery.Local.Point (pointMap)

variable {η : Wide} {γ : ℝ} (r : Room F q η γ) (j l : ℕ)
    {x : Point 2} (hx : ‖x‖ + (scale F j).val*q ≤ q)

def ceiling (F : Network.Flow.Frame κ) (η : Wide) (j : ℕ) :=
  tariff F (fun _ : Fin 1 => scale F j) η.val

theorem ceiling_nonneg : 0 ≤ ceiling F η j := (tariff_pos _ _ _).le

theorem mobile_bound (V : Values n (Mass F q)) :
    ‖mobile r j hx V‖ ≤ ceiling F η j * ‖V‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (ceiling_nonneg j) (norm_nonneg _))).mpr
    fun i => ((offsetBox j hx).product_bound η r.fit.one r.upper (fun _ => V i)).trans ?_
  rw [Fin.prod_univ_one]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm V i) (ceiling_nonneg j)

theorem fits_zero (h₀ : 0 ≤ q) : ‖(0 : Point 2)‖ + (scale F j).val*q ≤ q := by
  rw [norm_zero,zero_add]
  exact mul_le_of_le_one_left h₀ (scale_le_one F j)

def difference (h₀ : 0 ≤ q) (V : Values n (Mass F q)) :=
  mobile r j (fits_zero (F := F) j h₀) V - mobile r j hx V

theorem difference_bound (h₀ : 0 ≤ q) (V : Values n (Mass F q)) :
    ‖difference r j hx h₀ V‖ ≤ 2 * (ceiling F η j * ‖V‖) := by
  rw [two_mul]
  exact (norm_sub_le ..).trans (add_le_add (mobile_bound r j _ V) (mobile_bound r j hx V))

theorem delta (h : Window F q u k S a) (W : Fin k → Values n (Mass F q))
    (hp : ∃ p : ℤ, a.val = F.period^p) (h₀ : 0 ≤ q) (V : Values n (Mass F q))
    (y z : S) (hz : z.val = y.val + (a * scale F l).val • x) :
    pointMap h η r.fit.one r.upper W y (shrinkJet r l (difference r j hx h₀ V)) =
      pointMap h η r.fit.one r.upper W y (shrinkJet r (j+l) V) -
      pointMap h η r.fit.one r.upper W z (shrinkJet r (j+l) V) := by
  have he (X Y : Values n (Mass F q)) : shrinkJet r l (X - Y) =
      shrinkJet r l X - shrinkJet r l Y := by
    funext i
    exact map_sub _ _ _
  rw [difference,he,map_sub,slide r j l hx h W hp h₀ V y z hz]
  rw [slide r j l (fits_zero (F := F) j h₀) h W hp h₀ V y y (by rw [smul_zero,add_zero])]

theorem shift_exists (a : Spacing) (hj : (scale F j).val * (1+q) ≤ q)
    (y z : Point 2) (hd : ‖y-z‖ ≤ (a * scale F l).val * (scale F j).val) :
    ∃ x : Point 2, ‖x‖ ≤ (scale F j).val ∧ ‖x‖ + (scale F j).val*q ≤ q ∧
      z = y + (a * scale F l).val • x := by
  let c := a * scale F l
  have h₁ : ‖c.val⁻¹ • (z-y)‖ ≤ (scale F j).val := by
    rw [norm_smul_of_nonneg (inv_pos.mpr c.property).le,norm_sub_rev]
    exact (inv_mul_le_iff₀ c.property).mpr hd
  refine ⟨c.val⁻¹ • (z-y),h₁,?_,?_⟩
  · rw [norm_smul_of_nonneg (inv_pos.mpr c.property).le,norm_sub_rev]
    have he := (inv_mul_le_iff₀ c.property).mpr hd
    rw [mul_add,mul_one] at hj
    exact (add_le_add he le_rfl).trans hj
  rw [smul_inv_smul₀ c.property.ne',add_sub_cancel]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
