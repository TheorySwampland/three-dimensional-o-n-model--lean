module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Order.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Restriction.Coordinate
public import UniqueCFT.Analysis.Rigidity.Approx.Contact

/-! Complex formal arcs attached to real coefficient vectors. Order
in the source controls the order on every such arc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Fixed

open PowerSeries Terminal UniqueCFT.Rigidity

variable {ι : Type} [Fintype ι] {a : Arc ι}

/-- Each complex coordinate is the Taylor series of the corresponding
real scalar on the arc. -/
def Represents (a : Arc ι) (v : FormalMultilinearSeries ℝ ℝ (ι → ℝ)) : Prop :=
  ∀ i n, coeff n (a (MvPowerSeries.X i)) = (v.coeff n i : ℂ)

theorem exists_arc {v : FormalMultilinearSeries ℝ ℝ (ι → ℝ)} (hv : v 0 = 0) :
    ∃ a : Arc ι, IsLocalHom a ∧ Represents a v := by
  let z := fun i => PowerSeries.mk (fun n => (v.coeff n i : ℂ))
  have hz (i : ι) : constantCoeff (z i) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp only [z, coeff_mk, FormalMultilinearSeries.coeff, hv, _root_.zero_apply, Pi.zero_apply, Complex.ofReal_zero]
  have hs := MvPowerSeries.hasSubst_of_constantCoeff_zero hz
  refine ⟨MvPowerSeries.substAlgHom hs, ?_, ?_⟩
  · constructor
    intro p hp
    rw [MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    intro h
    apply (hp.map constantCoeff).ne_zero
    rw [MvPowerSeries.substAlgHom_apply]
    exact MvPowerSeries.constantCoeff_subst_eq_zero hs hz h
  intro i n
  rw [MvPowerSeries.substAlgHom_X]
  exact coeff_mk _ _

theorem constant (ha : IsLocalHom a) (p : MvPowerSeries ι ℂ) :
    constantCoeff (a p) = MvPowerSeries.constantCoeff p := by
  let c := MvPowerSeries.constantCoeff p
  have he : MvPowerSeries.constantCoeff (p - algebraMap ℂ _ c) = 0 := by
    rw [← MvPowerSeries.c_eq_algebraMap, map_sub, MvPowerSeries.constantCoeff_C, sub_self]
  have hz : constantCoeff (a (p - algebraMap ℂ _ c)) = 0 := by
    rw [arc_subst _ ha]
    exact MvPowerSeries.constantCoeff_subst_eq_zero
      (MvPowerSeries.hasSubst_of_constantCoeff_zero (centered_coordinate _ ha))
      (centered_coordinate _ ha) he
  rw [map_sub, AlgHom.commutes, ← C_eq_algebraMap, map_sub, constantCoeff_C] at hz
  exact sub_eq_zero.mp hz

theorem same_arc {n k : ℕ} {p q : MvPowerSeries ι ℂ} (ha : IsLocalHom a)
    (h : Approx.Same n p q) (hk : k < n) : coeff k (a p) = coeff k (a q) := by
  have he : (n : ℕ∞) ≤ MvPowerSeries.order (p-q) :=
    MvPowerSeries.nat_le_order fun i hi => by rw [map_sub, h i hi, sub_self]
  have hz := centered_coordinate a ha
  have h₁ : (1 : ℕ∞) ≤ ⨅ i, MvPowerSeries.order (a (MvPowerSeries.X i)) :=
    le_iInf fun i => MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr (hz i)
  apply MvPowerSeries.coeff_eq_of_lt_order_sub (d := Finsupp.single () k)
  rw [← map_sub, arc_subst _ ha]
  refine lt_of_lt_of_le ?_ (MvPowerSeries.le_order_subst
    (MvPowerSeries.hasSubst_of_constantCoeff_zero hz) (p-q))
  refine lt_of_lt_of_le ?_ (le_mul_of_one_le_left' h₁)
  exact lt_of_lt_of_le (by simpa using hk) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Fixed
end
