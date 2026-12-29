module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
import Mathlib.Tactic.NormNum

/-! Colour a cubic lattice by the three residues of its coordinates.
One colour gives separated centres and all colours together reach
every point within a single mesh step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Grid

open Critical QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (translationSite norm_latticePoint_translationSite_sub_le)

def code : (Fin 3 → Fin 10) ≃ Fin 1000 :=
  Fintype.equivOfCardEq (by norm_num [Fintype.card_fun])

def color (p : Site) : Fin 1000 :=
  code fun i => ⟨(p i % 10).toNat,by omega⟩

theorem apart (a : Spacing) {p q : Site} (hc : color p = color q) (h : p ≠ q) :
    10 * a.val ≤ dist (location a p) (location a q) := by
  obtain ⟨i,hi⟩ : ∃ i, p i ≠ q i := not_forall.mp (fun e => h (funext e))
  have he : (p i % 10).toNat = (q i % 10).toNat :=
    congrArg Fin.val (congrFun (code.injective hc) i)
  have hh : (10 : ℤ) ≤ |p i - q i| := by
    by_cases h' : p i ≤ q i
    · rw [abs_of_nonpos (sub_nonpos.mpr h')]
      omega
    rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h'))]
    omega
  have hs : (10 : ℝ) ≤ |(p i : ℝ) - q i| := by exact_mod_cast hh
  refine le_trans ?_ (dist_le_pi_dist _ _ i)
  rw [Real.dist_eq,location,location,← mul_sub,abs_mul,abs_of_pos a.property,mul_comm 10]
  exact mul_le_mul_of_nonneg_left hs a.property.le

theorem center (a : Spacing) (x : Point 2) : ∃ p : Site, dist x (location a p) ≤ a.val := by
  refine ⟨translationSite a.val x,?_⟩
  rw [dist_comm,dist_eq_norm]
  exact norm_latticePoint_translationSite_sub_le a.property x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Grid
end
