module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.BlockFourth

/-! Integer tiles and their enlarged reading regions. A lower bound on
the separation of tile centres keeps the physical lattice side length
out of the final weight on pairs of block indices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (tileIndex tileOrigin tileSide tileRemainder tileRemainder_mem tileOrigin_add_remainder)

variable {m n : ℕ}

def contactTile (m : ℕ) : Site → Site := tileIndex (8 * (m-1))

theorem contactTile_near (hm : 0 < m) (x : Site) :
    dist x (m • contactTile m x) ≤ (m:ℝ) := by
  let k := 8 * (m-1)
  have hs : tileSide k = (m:ℤ) := by
    rw [tileSide,Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
    omega
  have he : m • contactTile m x = tileOrigin k (tileIndex k x) := by
    funext i
    rw [Pi.smul_apply,nsmul_eq_mul,tileOrigin,hs]
    rfl
  rw [he,dist_eq_norm,show x - tileOrigin k (tileIndex k x) = tileRemainder k x from by
    rw [sub_eq_iff_eq_add',tileOrigin_add_remainder]]
  apply mem_box_norm.mp
  rw [Pressure.box_mem_iff]
  intro i
  have ht := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp (tileRemainder_mem k x) i)
  rw [hs] at ht
  omega

theorem norm_site_smul (hm : 0 < m) (x : Site) : ‖m • x‖ = (m:ℝ) * ‖x‖ := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  apply le_antisymm norm_nsmul_le
  rw [← le_div_iff₀' hp]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [le_div_iff₀' hp]
  have ht := norm_le_pi_norm (m • x) i
  rw [Pi.smul_apply,nsmul_eq_mul,Int.norm_eq_abs,Int.cast_mul,Int.cast_natCast,
    abs_mul,abs_of_pos hp,← Int.norm_eq_abs] at ht
  exact ht

theorem contactTile_dist (hm : 0 < m) (u v : Site) :
    dist (m • u) (m • v) = (m:ℝ) * ‖u-v‖ := by
  rw [dist_eq_norm,← smul_sub,norm_site_smul hm]

theorem contactTile_mem (hm : 0 < m) {x : Site} {R : ℕ} (h : ‖x‖ ≤ (m:ℝ) * R) :
    contactTile m x ∈ box (R+1) := by
  have hs := norm_le_norm_sub_add (m • contactTile m x) x
  rw [← dist_eq_norm,dist_comm,norm_site_smul hm] at hs
  rw [mem_box_norm,Nat.cast_add,Nat.cast_one]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hm : 0 < (m:ℝ))
  linarith only [hs,h,contactTile_near hm x]

theorem contactBlock_card (hm : 0 < m) (z : Site) {S : Finset Site}
    (hs : ∀ x ∈ S, dist x z ≤ 2 * (m:ℝ)) : S.card ≤ (5*m)^3 := by
  have hi : S.card ≤ (box (2*m)).card := by
    refine Finset.card_le_card_of_injOn (fun x => x-z) ?_ (fun _ _ _ _ h => sub_left_injective h)
    intro x hx
    rw [Finset.mem_coe,mem_box_norm,Nat.cast_mul,Nat.cast_ofNat,← dist_eq_norm]
    exact hs x hx
  rw [Pressure.box_card] at hi
  exact hi.trans (Nat.pow_le_pow_left (by omega) _)

theorem contactBlock_spinForm {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
    (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (hm : 0 < m) (hn : 4*m ≤ n) (z : Site) (S : Finset Site) :
    spinForm ν S (fun x => if dist x z ≤ 2*(m:ℝ) then amplitude ν n else 0) ≤
      (5 * (m:ℝ) / n)^3 := by
  let P (x : Site) := dist x z ≤ 2 * (m:ℝ)
  have hs : ∀ x ∈ S.filter P, dist x z ≤ 2 * (m:ℝ) := fun _ hx => (Finset.mem_filter.mp hx).2
  rw [spinForm_filter ν S (fun _ => amplitude ν n) P,div_pow]
  refine (spinForm_constant_le hg (by omega : 0 < n) ?_).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast contactBlock_card hm z hs) (by positivity))
  intro x hx y hy
  rw [mem_box_norm,← dist_eq_norm]
  refine (dist_triangle_right _ _ z).trans ((add_le_add (hs y hy) (hs x hx)).trans ?_)
  have hl : 4 * (m:ℝ) ≤ n := by exact_mod_cast hn
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
