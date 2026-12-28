module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Ramification.Branch
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.FieldTheory.Separable

/-! All roots of a monic generically separable polynomial on a formal
complex disc are series in a common ramified parameter. The same change
of variable is used for all roots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Ramification

abbrev Disc := PowerSeries ℂ

open Polynomial

theorem split_axis (p : Polynomial Disc) (hp : p.Monic)
    (hs : (p.map (algebraMap Disc (FractionRing Disc))).Separable) :
    ∃ e > 0, ∃ g : Disc →ₐ[ℂ] Disc, g PowerSeries.X = PowerSeries.X^e ∧
      ∃ r : Fin p.natDegree → Disc, Function.Injective r ∧
        ∀ k, p.eval₂ g.toRingHom (r k) = 0 ∧ p.derivative.eval₂ g.toRingHom (r k) ≠ 0 := by
  classical
  let K := FractionRing Disc
  let q := p.map (algebraMap Disc K)
  let L := q.SplittingField
  have : CharZero Disc := charZero_of_injective_ringHom (PowerSeries.C (R := ℂ)).injective
  let B := integralClosure Disc L
  let : Algebra ℂ B := ((algebraMap Disc B).comp (algebraMap ℂ Disc)).toAlgebra
  have : IsScalarTower ℂ Disc B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hi : Function.Injective (algebraMap Disc B) := by
    intro x y h
    apply (algebraMap K L).injective.comp (IsFractionRing.injective Disc K)
    exact congrArg (fun z : B => z.val) h
  obtain ⟨e,he,φ,hφ,hx⟩ := branch hi
  have hc : Fintype.card (q.rootSet L) = p.natDegree :=
    (card_rootSet_eq_natDegree hs (SplittingField.splits q)).trans
      (natDegree_map_eq_of_injective (IsFractionRing.injective Disc K) _)
  let b := Fintype.equivOfCardEq (show Fintype.card (Fin p.natDegree) =
    Fintype.card (q.rootSet L) by rw [Fintype.card_fin,hc])
  let z (k : Fin p.natDegree) : L := (b k).val
  have hz (k) : p.eval₂ (algebraMap Disc L) (z k) = 0 := by
    have h := aeval_eq_zero_of_mem_rootSet (b k).property
    change (p.map (algebraMap Disc K)).eval₂ (algebraMap K L) (z k) = 0 at h
    rw [eval₂_map] at h
    exact h
  have hd (k) : p.derivative.eval₂ (algebraMap Disc L) (z k) ≠ 0 := by
    have h := hs.aeval_derivative_ne_zero (aeval_eq_zero_of_mem_rootSet (b k).property)
    rw [derivative_map,aeval_def,eval₂_map] at h
    exact h
  let y (k : Fin p.natDegree) : B := ⟨z k,⟨p,hp,hz k⟩⟩
  let g := φ.comp (IsScalarTower.toAlgHom ℂ Disc B)
  have test (a : Polynomial Disc) (k) :
      a.eval₂ g.toRingHom (φ (y k)) = 0 ↔ a.eval₂ (algebraMap Disc L) (z k) = 0 := by
    have hj : Function.Injective (algebraMap B L) := Subtype.val_injective
    change a.eval₂ (φ.toRingHom.comp (algebraMap Disc B)) (φ.toRingHom (y k)) = 0 ↔ _
    rw [← hom_eval₂,
      map_eq_zero_iff φ.toRingHom hφ,← map_eq_zero_iff (algebraMap B L) hj,
      hom_eval₂,← IsScalarTower.algebraMap_eq Disc B L]
    rfl
  refine ⟨e,he,g,hx,fun k => φ (y k),?_,fun k => ⟨(test _ k).mpr (hz k),
    fun h => hd k ((test _ k).mp h)⟩⟩
  intro i j h
  exact b.injective (Subtype.ext (congrArg (fun x : B => x.val) (hφ h)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Ramification
end
