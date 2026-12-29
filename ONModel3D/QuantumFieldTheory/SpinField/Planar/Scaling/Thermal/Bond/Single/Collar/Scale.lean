module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Collar.Space
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius

/-! Dilation pulls the open shell record back to the matching annulus and preserves the quadratic prediction bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Collar

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Pairing (integrableWords_of_limit)
open Collision (HasProducts)
open QFTInfra.Foundation (Point)
open scoped InnerProductSpace Topology BoundedContinuousFunction

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {hS : IsRawField S} {u : ℕ → ℕ} {hu : ∀ i, 0 < u i} {a ε : ℝ}

variable {r B b Δ : ℝ} {v w : Magnetic Q} {F : Test}

open Planar.Recovery.Strong.Magnetic (info info_le record evaluate Window)

theorem observation (s : Spacing) (a Δ : ℝ) :
    @Measurable (Field 2) (Field 2) (info (shell (s.val*a))) (info (shell a)) (field Δ s) := by
  unfold info
  apply measurable_comap_iff.mpr
  let _ : MeasurableSpace (Field 2) := info (shell (s.val*a))
  refine Measurable.of_eval fun g => ?_
  let k := Dilation.pull (reciprocalScale s) g.val
  let e := (Dilation.space (reciprocalScale s)).toHomeomorph
  have hc : HasCompactSupport ⇑k := g.property.1.comp_homeomorph e
  have hk : tsupport ⇑k ⊆ shell (s.val*a) := by
    intro x hx
    have hu := g.property.2 (tsupport_comp_subset_preimage ⇑g.val e.continuous hx)
    change radius (s.val⁻¹ • x) ∈ Set.Ioo (a/4) (a/2) at hu
    have hr : radius (s.val⁻¹ • x) = s.val⁻¹ * radius x :=
      Stress.Geometry.radius_smul (inv_pos.mpr s.property).le x
    rw [Set.mem_Ioo,hr,← div_eq_inv_mul,lt_div_iff₀ s.property,div_lt_iff₀ s.property] at hu
    exact ⟨by linarith only [hu.1],by linarith only [hu.2]⟩
  exact measurable_const.mul (evaluate hc hk)

variable (sc : Scales Q Δ)

theorem move (s : Spacing) (hv : Germ a v) :
    Germ (s.val*a) (action sc s v) := by
  obtain ⟨X,hm,hX,rfl⟩ := hv
  have ht := hX.comp_measurePreserving (preserves sc s)
  refine ⟨_,hm.comp (observation s _ _),ht,?_⟩
  apply Lp.ext
  refine ht.coeFn_toLp.trans ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_compMeasurePreserving _ (preserves sc s)).symm
  exact (preserves sc s).quasiMeasurePreserving.ae_eq_comp hX.coeFn_toLp.symm

theorem contract (s : Spacing) (F : Test) :
    ‖project s.val (action sc s (probe Q F))‖^2 ≤ ‖project 1 (probe Q F)‖^2 := by
  let v := action sc s (probe Q F)
  let w := project s.val v
  let t := reciprocalScale s
  have hg : Germ 1 (action sc t w) := by
    have hm := move sc t (germ s.val v)
    rwa [show t.val*s.val = 1 from inv_mul_cancel₀ s.property.ne'] at hm
  have hi : action sc t v = probe Q F := by
    unfold v t
    rw [action_probe,action_probe,← resize_mul,show Dilation.mesh s (reciprocalScale s) = ⟨1,one_pos⟩
      from Subtype.ext (mul_inv_cancel₀ s.property.ne'), resize_one]
  have he := score (v := probe Q F) hg
  have hh : ⟪probe Q F,action sc t w⟫_ℝ = ‖w‖^2 := by
    rw [← hi,LinearIsometry.inner_map_map,← inner (germ s.val v),real_inner_self_eq_norm_sq]
  rw [hh,LinearIsometry.norm_map] at he
  exact (show ‖w‖^2 = 2 * ‖w‖^2 - ‖w‖^2 by ring).trans_le he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Collar
end
