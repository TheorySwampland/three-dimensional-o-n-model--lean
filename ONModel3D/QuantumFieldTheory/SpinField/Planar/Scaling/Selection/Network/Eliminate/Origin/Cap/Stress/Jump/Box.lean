module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Law.Definition
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-! The flux through a slab away from the marked plane is the difference
of two plane integrals. The side faces lie outside the support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Jump

open Set MeasureTheory QFTInfra.Foundation

variable {R a b : ℝ} {J : Fin 3 → Point 2 → ℝ} {H : Point 2 → ℝ}

def corner (t r : ℝ) : Point 2 := Fin.cons t fun _ => r

def slab (R a b : ℝ) := Icc (corner a (-R)) (corner b R)

theorem mem_slab {x : Point 2} :
    x ∈ slab R a b ↔ x 0 ∈ Icc a b ∧ ∀ i : Fin 2, |x i.succ| ≤ R := by
  constructor
  · intro hx
    exact ⟨⟨hx.1 0,hx.2 0⟩,fun i => abs_le.mpr ⟨hx.1 i.succ,hx.2 i.succ⟩⟩
  rintro ⟨ht,hx⟩
  exact ⟨fun i => Fin.cases ht.1 (fun j => (abs_le.mp (hx j)).1) i,
    fun i => Fin.cases ht.2 (fun j => (abs_le.mp (hx j)).2) i⟩

private theorem face (hJ : ∀ i x, J i x ≠ 0 → ∀ k, |x k| < R) (t : ℝ) :
    (∫ z in Icc (fun _ : Fin 2 => -R) (fun _ => R), J 0 (Fin.cons t z)) =
      ∫ z : ℂ, J 0 ![t,z.re,z.im] := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact (Complex.volume_preserving_equiv_pi.integral_comp'
      (fun z => J 0 (Fin.cons t z))).symm
  intro z hz
  by_contra h
  apply hz
  exact ⟨fun i => (abs_lt.mp (hJ _ _ h i.succ)).1.le,fun i => (abs_lt.mp (hJ _ _ h i.succ)).2.le⟩

private theorem side (hJ : ∀ i x, J i x ≠ 0 → ∀ k, |x k| < R)
    (i : Fin 2) (t r : ℝ) (hr : R ≤ |r|) (A : Set (Fin 2 → ℝ)) :
    (∫ z in A, J i.succ (i.succ.insertNth (corner t r i.succ) z)) = 0 := by
  refine integral_eq_zero_of_ae (.of_forall fun z => ?_)
  by_contra h
  have h' := hJ _ _ h i.succ
  rw [Fin.insertNth_apply_same] at h'
  exact h'.not_ge hr

theorem flux_slab (hJ : ∀ i x, J i x ≠ 0 → ∀ k, |x k| < R)
    (hD : ∀ x : Point 2, x 0 ≠ 0 → ∀ i, DifferentiableAt ℝ (J i) x)
    (hi : Integrable H)
    (hdiv : ∀ x : Point 2, x 0 ≠ 0 → H x = ∑ i, fderiv ℝ (J i) x (Pi.single i 1))
    (hR : 0 < R) (hab : a ≤ b) (hn : 0 ∉ Icc a b) :
    (∫ x in slab R a b, H x) =
      (∫ z : ℂ, J 0 ![b,z.re,z.im]) - ∫ z : ℂ, J 0 ![a,z.re,z.im] := by
  have hle : corner a (-R) ≤ corner b R :=
    fun i => Fin.cases hab (fun _ => neg_le_self hR.le) i
  have hx (x : Point 2) (hm : x ∈ slab R a b) : x 0 ≠ 0 :=
    fun he => hn (he ▸ (mem_slab.mp hm).1)
  have he : EqOn H (fun x => ∑ i, fderiv ℝ (J i) x (Pi.single i 1)) (slab R a b) :=
    fun x hm => hdiv x (hx x hm)
  have ht := integral_divergence_of_hasFDerivAt_off_countable' (n := 2) _ _ hle J
    (fun i => fderiv ℝ (J i)) ∅ countable_empty
    (fun i x hm => (hD x (hx x hm) i).continuousAt.continuousWithinAt)
    (fun x hm i => (hD x (hx x ⟨fun j => (hm.1 j trivial).1.le,
      fun j => (hm.1 j trivial).2.le⟩) i).hasFDerivAt)
    (hi.integrableOn.congr_fun he measurableSet_Icc)
  refine (setIntegral_congr_fun measurableSet_Icc he).trans (ht.trans ?_)
  rw [Fin.sum_univ_succ]
  have hz := side hJ
  simp only [hz _ _ R (le_abs_self _), hz _ _ (-R) (le_abs_self R |>.trans_eq (abs_neg R).symm),
    sub_self,Finset.sum_const_zero,add_zero,Fin.insertNth_zero']
  exact congrArg₂ (· - ·) (face hJ b) (face hJ a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Jump
end
