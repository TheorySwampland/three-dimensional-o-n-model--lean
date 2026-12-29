module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Window

/-! Disjoint supports on each pair imply full four-slot separation
at every dyadic enlargement of the outer window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation

open Critical Filter MeasureTheory
open Critical.Interaction hiding radius
open QFTInfra.Foundation Collision
open FirstZero.Ball (RealWord Separate integrate)
open scoped Topology ComplexConjugate

variable {P : FieldLaw 2} {H A : Dipole} {K : Kernel 2} {M : MomentFamily 2} {Δ : ℝ}
    {n : ℕ} {l : Fin n → Fin 2} {f : Fin n → RealTest}

open QFTInfra.CFT Stress Stress.Geometry
open FirstZero.Ball (reading)

open Stress.Insertion.Radial (Good)
variable {u v : Plane} {r : ℝ}

theorem resized {f : RealTest} (hr : 0 < r) :
    tsupport ⇑(resize f r) ⊆ (fun y => r⁻¹ • y) ⁻¹' tsupport ⇑f := by
  refine closure_minimal ?_ ((isClosed_tsupport _).preimage (continuous_const_smul _))
  intro y hy
  refine subset_closure ?_
  change f (r⁻¹ • y) ≠ 0
  intro he
  apply hy
  rw [resize_apply _ hr,he,mul_zero]

theorem high {f : RealTest} (hf : ∀ x : Point 2, ‖x‖ ≤ 8 → f x = 0) :
    tsupport ⇑f ⊆ {x | 8 ≤ ‖x‖} := by
  exact closure_minimal (fun x hx => le_of_not_gt fun he => hx (hf x he.le))
    (isClosed_le continuous_const continuous_norm)

theorem low {f : RealTest} (hf : ∀ x : Point 2, 1/16 < ‖x‖ → f x = 0) :
    tsupport ⇑f ⊆ {x | ‖x‖ ≤ 1/16} := by
  exact closure_minimal (fun x hx => le_of_not_gt fun he => hx (hf x he))
    (isClosed_le continuous_norm continuous_const)

theorem cross_support {f g : RealTest} (hr : 1 ≤ r)
    (hf : ∀ x : Point 2, ‖x‖ ≤ 8 → f x = 0) (hg : ∀ x : Point 2, 1/16 < ‖x‖ → g x = 0) :
    Disjoint (tsupport ⇑(resize f r)) (tsupport ⇑g) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have ht := one_pos.trans_le hr
  have hh : 8 ≤ ‖r⁻¹ • x‖ := high hf (resized ht hx)
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le)] at hh
  have hb := hh.trans (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hr))
  have hc : ‖x‖ ≤ 1/16 := low hg hy
  linarith only [hb,hc]

theorem Windows.apart (h : Windows A H) (hr : 1 ≤ r) : Apart (A.scale r) H := by
  have ht := one_pos.trans_le hr
  have ha := h.outer.admissible.scale ht
  have hb := h.inner.admissible
  have hd : Disjoint (tsupport ⇑(A.scale r).1) (tsupport ⇑(A.scale r).2) :=
    (Disjoint.preimage (fun y => r⁻¹ • y) h.outer.disjoint).mono (resized ht) (resized ht)
  have he (i j) : Disjoint (tsupport ⇑(block (A.scale r) i)) (tsupport ⇑(block H j)) := by
    have hf (x) (hx : ‖x‖ ≤ 8) : (block A i) x = 0 := by
      fin_cases i
      · exact (h.far _ hx).1
      exact (h.far _ hx).2
    have hg (x) (hx : 1/16 < ‖x‖) : (block H j) x = 0 := by
      fin_cases j
      · exact (h.near _ hx).1
      exact (h.near _ hx).2
    have hm : block (A.scale r) i = resize (block A i) r := by fin_cases i <;> rfl
    rw [hm]
    exact cross_support hr hf hg
  constructor
  · intro i
    fin_cases i
    · exact ha.1.1
    · exact ha.2.1
    · exact hb.1.1
    exact hb.2.1
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact hd
  · exact he 0 0
  · exact he 0 1
  · exact hd.symm
  · exact (hij rfl).elim
  · exact he 1 0
  · exact he 1 1
  · exact (he 0 0).symm
  · exact (he 1 0).symm
  · exact (hij rfl).elim
  · exact h.inner.disjoint
  · exact (he 0 1).symm
  · exact (he 1 1).symm
  · exact h.inner.disjoint.symm
  exact (hij rfl).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation
end
