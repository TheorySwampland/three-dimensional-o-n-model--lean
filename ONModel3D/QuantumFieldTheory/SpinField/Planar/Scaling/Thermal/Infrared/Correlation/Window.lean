module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Smear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Heated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Outer

/-! Support of the two observation windows. The outer pair remains
separated under any enlargement, and the same inner pair can be rotated
by all signed permutations. -/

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

structure Active (H : Dipole) : Prop where
  admissible : H.Admissible
  disjoint : Disjoint (tsupport ⇑H.1) (tsupport ⇑H.2)
  positive : ∃ u : Plane, 0 < density H u

structure Windows (A H : Dipole) : Prop where
  outer : Active A
  far : A.Distant
  inner : Active H
  near : H.Inside
  origin : H.1 0 = 0 ∧ H.2 0 = 0

theorem Active.rotate (ha : Active H) (γ : Cubic) : Active (H.rotate γ) := by
  refine ⟨ha.admissible.rotate γ,?_,?_⟩
  · let T := γ.pointEquiv.toHomeomorph
    change Disjoint (tsupport (⇑H.1 ∘ T)) (tsupport (⇑H.2 ∘ T))
    rw [tsupport_comp_eq_preimage,tsupport_comp_eq_preimage]
    exact Disjoint.preimage T ha.disjoint
  obtain ⟨u,hu⟩ := ha.positive
  refine ⟨γ.pointEquiv.symm ∘ u,?_⟩
  simpa only [density,Dipole.rotate,Function.comp_apply,
    ConstructiveQFT.Model.Ising3D.ScalingLimit.CubicLabel.orbitProbe_apply,
    ContinuousLinearEquiv.apply_symm_apply] using hu

theorem Windows.rotate (h : Windows A H) (γ : Cubic) : Windows A (H.rotate γ) := by
  refine ⟨h.outer,h.far,h.inner.rotate γ,h.near.rotate γ,?_⟩
  simpa only [Dipole.rotate,
    ConstructiveQFT.Model.Ising3D.ScalingLimit.CubicLabel.orbitProbe_apply,map_zero] using h.origin

theorem Active.distinct (ha : Active H) (hu : density H u ≠ 0) : Function.Injective u := by
  have hz : u 0 ≠ u 1 := by
    intro he
    have hh : H.1 (u 0) ≠ 0 ∧ H.2 (u 1) ≠ 0 := mul_ne_zero_iff.mp hu
    exact Set.disjoint_left.mp ha.disjoint (subset_tsupport _ hh.1)
      (he.symm ▸ subset_tsupport _ hh.2)
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact (hz hij).elim
  · exact (hz hij.symm).elim
  · rfl

theorem inner_small (ha : Active H) (hn : H.Inside) (ho : H.1 0 = 0 ∧ H.2 0 = 0)
    (hu : density H u ≠ 0) : Small ((2:ℝ) • u) := by
  have hh : H.1 (u 0) ≠ 0 ∧ H.2 (u 1) ≠ 0 := mul_ne_zero_iff.mp hu
  have ht (i) : u i ≠ 0 := by
    intro he
    fin_cases i
    · exact hh.1 (he ▸ ho.1)
    exact hh.2 (he ▸ ho.2)
  have hl (i) : radius (((2:ℝ) • u) i) ≤ 1/4 := by
    rw [Pi.smul_apply,radius_smul zero_le_two]
    have hu' : ‖u i‖ ≤ 1/16 := by
      by_contra! hs
      fin_cases i
      · exact hh.1 (hn _ hs).1
      exact hh.2 (hn _ hs).2
    have hd := Collision.Ring.radius_le_two_norm (u i)
    rw [interaction_radius] at hd
    linarith only [hu',hd]
  refine ⟨⟨?_,fun i => smul_ne_zero (two_ne_zero : (2:ℝ) ≠ 0) (ht i),fun i => (hl i).trans_lt
    (by norm_num)⟩,hl⟩
  exact fun _ _ hij => ha.distinct hu (smul_right_injective (Point 2) (two_ne_zero : (2:ℝ) ≠ 0) hij)

theorem Windows.shell (h : Windows A H) (w : Layout) (hw : mass A H w ≠ 0) :
    Shell w.1 w.2 := by
  have hh : density A w.1 ≠ 0 ∧ density H w.2 ≠ 0 := mul_ne_zero_iff.mp hw
  have ha : A.1 (w.1 0) ≠ 0 ∧ A.2 (w.1 1) ≠ 0 := mul_ne_zero_iff.mp hh.1
  have hr (i) : 8 < radius (w.1 i) := by
    have hs : 8 < ‖w.1 i‖ := by
      by_contra! hn
      fin_cases i
      · exact ha.1 (h.far _ hn).1
      exact ha.2 (h.far _ hn).2
    exact hs.trans_le ((Collision.norm_le_radius _).trans_eq (interaction_radius _))
  have hz (i) : w.1 i ≠ 0 := by
    intro he
    have := hr i
    rw [he] at this
    norm_num [radius] at this
  have hi (i) : radius (inverted w.1 i) ≤ 1/4 := by
    rw [inverted,Function.comp_apply,Stress.Insertion.Radial.inv_radius (hz i),one_div]
    exact inv_anti₀ (by norm_num) (by linarith only [hr i])
  refine ⟨fun i => by linarith only [hr i],⟨⟨?_,fun i => Stress.Insertion.Radial.inv_ne
    (hz i),fun i => (hi i).trans_lt (by norm_num)⟩,hi⟩,
    inner_small h.inner h.near h.origin hh.2⟩
  exact Stress.Insertion.Radial.inv_injective.comp (h.outer.distinct hh.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation
end
