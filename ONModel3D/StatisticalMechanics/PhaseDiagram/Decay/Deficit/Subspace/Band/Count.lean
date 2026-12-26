module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Band.Slot

/-! Product of the relative dyadic lengths and the number of position entries in a band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset MeasureTheory

variable {A ε b : ℝ} {R r k f : ℕ} {p : ℤ} {M : Mesh A R r p ε}
    {T : Finset (Fin f)} {l : Fin f → Fin M.B}

namespace Band

variable (D : Band M k b T l)

/-- Relative product of the frequency lengths. -/
def volume : ℝ := ∏ e, (D.d e:ℝ) / R

theorem volume_pos : 0 < D.volume := prod_pos fun e _ =>
  div_pos (Nat.cast_pos.mpr (D.positive e)) (Nat.cast_pos.mpr M.scales.radius)

theorem volume_le : D.volume ≤ 1 :=
  prod_le_one₀ (fun _ _ => by positivity)
    fun e _ => (div_le_one (Nat.cast_pos.mpr M.scales.radius)).mpr
      (Nat.cast_le.mpr (D.le_radius e))

theorem volume_pow (c : ℝ) :
    D.volume^c = ∏ e, ((D.d e:ℝ) / R)^c :=
  (Real.finsetProd_rpow univ (fun e => (D.d e:ℝ) / R) (fun _ _ => by positivity) c).symm

theorem dimension_eq :
    D.volume^(-(3:ℝ)) = ∏ e, ((R:ℝ)/(D.d e:ℝ))^3 := by
  rw [Real.rpow_neg D.volume_pos.le, ← Real.inv_rpow D.volume_pos.le, real_pow_three,
    volume, ← prod_inv_distrib, ← prod_pow]
  simp only [inv_div]

end Band

theorem Mesh.region_subset (M : Mesh A R r p ε) (T : Finset (Fin f)) (l : Fin f → Fin M.B) (e) :
    M.region T l e ⊆ front₀ p 0 R R := by
  intro x hx
  have h := mem_front₀.mp (M.region_range _ _ _ hx)
  rw [mem_front₀]
  omega

theorem Mesh.position_count (M : Mesh A R r p ε) (T : Finset (Fin f)) (l : Fin f → Fin M.B) :
    (Fintype.card (M.Position T l) : ℝ) ≤ (75 * (R:ℝ)^3)^f := by
  rw [Fintype.card_coe, Fintype.card_piFinset, Nat.cast_prod]
  have he (e : Fin f) : (#(M.region T l e):ℝ) ≤ 75 * (R:ℝ)^3 :=
    (Nat.cast_le.mpr (card_le_card (M.region_subset _ _ _))).trans (front_cube p M.scales.radius)
  simpa using prod_le_prod₀ (s := (univ : Finset (Fin f)))
    (fun e _ => Nat.cast_nonneg (α := ℝ) #(M.region T l e)) (fun e _ => he e)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
