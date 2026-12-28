module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Parity

/-! A coordinate half-turn preserves the real trace state,
including turns which exchange the two antipodes. Consequently
its projection is fixed in any intertwining first-band image. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open Stress.Insertion.Radial
open Stress.Geometry
open Crossing (Spectrum)
open Crossing.Mobius (point point_injective frame)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ t : ℝ} {Q : FieldLaw 2} {μ : Spectrum}

open Leg (pair half Magnetic Geometry)

def exchange (i : Fin 3) : Equiv.Perm (Fin 4) :=
  if i = 0 then Equiv.refl _ else Equiv.swap 2 3

theorem frame_exchange (i : Fin 3) (ht : 0 < t) (ht' : t < 1) (j : Fin 2) :
    let a := doublet ht ht' j
    Fin.append a.outer (half i ∘ a.point) = Fin.append a.outer a.point ∘ exchange i := by
  intro a
  have he : half i (position t) = if i = 0 then position t else -position t := by
    ext l
    rw [Leg.half_apply]
    by_cases hl : l = 0
    · subst l
      by_cases hi : i = 0 <;> simp [hi,eq_comm]
    split_ifs <;> simp [position,axis,Pi.single_eq_of_ne hl]
  have hn : half i (-position t) = -half i (position t) := by
    rw [half,← plane_mulVec,Matrix.mulVec_neg,plane_mulVec]
  by_cases hi : i = 0
  · rw [ite_eq_left hi] at he
    rw [he] at hn
    rw [exchange,ite_eq_left hi]
    funext k
    fin_cases k
    · rfl
    · rfl
    · exact he
    · exact hn
  rw [ite_eq_right hi] at he
  rw [he,neg_neg] at hn
  rw [exchange,ite_eq_right hi]
  funext k
  fin_cases k
  · rfl
  · rfl
  · exact he
  · exact hn

variable (h : Geometry K Δ)
include h

theorem fixed_doublet (i : Fin 3) (ht : 0 < t) (ht' : t < 1) (j : Fin 2) :
    let v := vector (magneticExtension K) Δ (doublet ht ht' j)
    Leg.flip K Δ i v = v := by
  let a := doublet ht ht' j
  intro v
  have hl : Fin.append a.label a.label ∘ exchange i = Fin.append a.label a.label := by
    funext k
    rw [exchange]
    split <;> fin_cases k <;> rfl
  have hx := frame_exchange i ht ht' j
  have hh : ⟪v,Leg.flip K Δ i v⟫_ℝ = ⟪v,v⟫_ℝ := by
    have hq := a.good.plane (Leg.pair_lt i).ne (-Real.pi)
    have he := reindex h.conformal (Fin.append a.label a.label)
      (a.joint_distinct a) (exchange i)
    erw [hl,← hx] at he
    unfold v
    rw [Leg.flip,vector_eq_state,turn_state h.conformal (Leg.pair_lt i).ne _ _ a.good,
      inner_state h.conformal _ a.good _ hq,inner_state h.conformal _ a.good _ a.good]
    exact congrArg ((a.scale Δ)⁻¹ * ·) he
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_left,inner_sub_right,inner_sub_right,h.flip_inner,hh,
    real_inner_comm v (Leg.flip K Δ i v),hh,sub_self]

theorem fixed (i : Fin 3) : Leg.flip K Δ i (base K Δ) = base K Δ := by
  have hv : Leg.flip K Δ i (vacuum K Δ) = vacuum K Δ := by
    have he : half i ∘ emptyWord.point = emptyWord.point := by funext k; exact Fin.elim0 k
    rw [vacuum,Leg.flip,vector_eq_state,turn_state h.conformal (Leg.pair_lt i).ne _ _
      emptyWord.good]
    exact congrArg (state _ _ _) he
  rw [base,centered,map_sub,hv,shell,map_smul,map_sum]
  simp only [fixed_doublet h]

theorem source_fixed {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {C : ProperCone ℝ E} (R : Turns C)
    (J : E →ₗᵢ[ℝ] Magnetic K Δ) (hj : ∀ i x, J (R.move i x) = Leg.flip K Δ i (J x))
    (i : Fin 3) : R.move i (source J) = source J := by
  apply ext_inner_left ℝ
  intro x
  have he := (R.move i).inner_map_map (R.move i x) (source J)
  rw [R.twice] at he
  rw [he,source_test,source_test,hj]
  simpa only [fixed h] using h.flip_inner i (J x) (base K Δ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole
end
