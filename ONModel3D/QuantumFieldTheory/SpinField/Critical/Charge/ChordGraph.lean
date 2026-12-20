module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.ChordBond

/-! Restriction of the torus weight to one chord per site. Planar and
axial couplings use the same edge set as the original torus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle

open MeasureTheory StatisticalMechanics.PhaseDiagram Multi
open scoped InnerProductSpace

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {T : Type} [AddCommGroup T]

def target (π : Site →+ T) (e : T × Fin 3) := e.1 + π (Pi.single e.2 1)

variable [Fintype T]

def chordGraph (hβ : 0 ≤ β) (π : Site →+ T) (c : T → Chord (Transverse i j)) :
    EasyPlane T (T × Fin 3) where
  left := Prod.fst
  right := target π
  planar e := planarCoupling β (c e.1) (c (target π e))
  axial e := axialCoupling β (c e.1) (c (target π e))
  field := localField Prod.fst (target π)
    (fun e => endpointField β (c e.1) (c (target π e)))
    (fun e => endpointField β (c (target π e)) (c e.1))
  easy _ := axial_le hβ _ _

def offset (β : ℝ) (π : Site →+ T) (c : T → Chord (Transverse i j)) : ℝ :=
  ∑ e : T × Fin 3, β * ⟪(c e.1).base,(c (target π e)).base⟫_ℝ

theorem energy_alongSpin (h : i ≠ j) (hβ : 0 ≤ β) (π : Site →+ T)
    (c : T → Chord (Transverse i j)) (ω : T → Rotor) :
    β * torusEnergy π (alongSpin h c ω) = offset β π c + (chordGraph hβ π c).energy ω := by
  have ht : β * torusEnergy π (alongSpin h c ω) =
      ∑ e : T × Fin 3, β * ⟪(chordSpin h (c e.1) (ω e.1)).val,
        (chordSpin h (c (target π e)) (ω (target π e))).val⟫_ℝ := by
    simp only [torusEnergy,alongSpin,target,Fintype.sum_prod_type,Finset.mul_sum]
  rw [ht]
  simp only [inner_chordSpin,offset,EasyPlane.energy,chordGraph,
    sum_localField _ _ _ _ (fun v => axis (ω v)),Finset.sum_add_distrib]
  ring

theorem weight_alongSpin (h : i ≠ j) (hβ : 0 ≤ β) (π : Site →+ T)
    (c : T → Chord (Transverse i j)) (ω : T → Rotor) :
    torusWeight β π (alongSpin h c ω) =
      Real.exp (offset β π c) * (chordGraph hβ π c).weight ω := by
  rw [torusWeight,energy_alongSpin h hβ,Real.exp_add,EasyPlane.weight]

theorem remove_offset (h : i ≠ j) (hβ : 0 ≤ β) (π : Site →+ T)
    (c : T → Chord (Transverse i j)) (w : T → Profile) {F : (T → Rotor) → ℝ}
    (hp : 0 < ∫ ω, F ω * torusWeight β π (alongSpin h c ω) ∂productLaw w) :
    0 < ∫ ω, F ω * (chordGraph hβ π c).weight ω ∂productLaw w := by
  simp only [weight_alongSpin h hβ,mul_left_comm (F _) (Real.exp (offset β π c)),
    integral_const_mul] at hp
  exact pos_of_mul_pos_right hp (Real.exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle
end
