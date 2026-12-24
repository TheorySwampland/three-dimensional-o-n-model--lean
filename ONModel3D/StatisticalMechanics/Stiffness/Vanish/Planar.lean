module

public import ONModel3D.StatisticalMechanics.Stiffness.Generator.Unit
public import ONModel3D.StatisticalMechanics.Stiffness.Plane.Result
public import ONModel3D.StatisticalMechanics.Stiffness.Vanish.Conserved
public import ONModel3D.StatisticalMechanics.Stiffness.Vanish.Result

/-! In the planar model the response to the unit rotation vanishes when the
two-point function along each axis decays faster than the inverse distance and
the regular twist symbols are positive. The plane inequality supplies the
bounds of the plane sums, and the Gibbs property supplies conservation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness

open Filter MeasureTheory PhaseDiagram
open scoped InnerProductSpace Topology ComplexOrder

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {e f : Spin 2}

namespace Vanish

/-- The plane inequality over an arbitrary finite part of the plane. -/
theorem layer_le (hβ : 0 < β) (hν : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    (h : ⟪e.val, f.val⟫_ℝ = 0) (i : Fin 3) {t : ℕ} (ht : 1 ≤ t) (s : Finset Site)
    (hs : ∀ x ∈ s, x i = t) :
    ∑ x ∈ s, |twist β ν (planeRotation e f) (planeRotation e f) i i x| ≤
      β * spinTwoPoint ν (Pi.single i ((2 * t : ℕ) : ℤ)) := by
  obtain ⟨hm, hb⟩ := plane_twist_le hβ hν hg h i (t := (t : ℤ)) (by exact_mod_cast ht)
  let g : ↥s ↪ {z : Site // z i = 0} := ⟨fun x => ⟨x.val - Pi.single i (t : ℤ), by
    rw [Pi.sub_apply, Pi.single_eq_same, hs x.val x.property, sub_self]⟩, fun x y hxy =>
      Subtype.ext (sub_left_injective (congrArg Subtype.val hxy))⟩
  have hl := hm.sum_le_tsum (s.attach.map g) fun _ _ => abs_nonneg _
  rw [Finset.sum_map] at hl
  have he (x : ↥s) : (Pi.single i (t : ℤ) + (g x).val : Site) = x.val := add_sub_cancel _ _
  simp only [he] at hl
  rw [← Finset.sum_attach]
  refine hl.trans (hb.trans_eq ?_)
  rw [spinTwoPoint]
  push_cast
  rfl

theorem tendsto_double {g : ℕ → ℝ} (h : Tendsto (fun t : ℕ => t * g t) atTop (𝓝 0)) (β : ℝ) :
    Tendsto (fun t : ℕ => t * (β * g (2 * t))) atTop (𝓝 0) := by
  have hd := (h.comp (tendsto_id.const_mul_atTop' two_pos)).const_mul (β / 2)
  rw [mul_zero] at hd
  refine hd.congr fun t => ?_
  simp only [Function.comp_apply, id]
  push_cast
  ring

end Vanish

/-- Decay of the two-point function faster than the inverse distance removes
the planar response. Apart from the regular positive symbols no further property
of the twist is assumed. -/
theorem planar_response_zero (hβ : 0 < β) (hν : IsTranslationInvariant ν)
    (hg : IsGibbsState β ν) (h : ⟪e.val, f.val⟫_ℝ = 0) {F : Fin 3 → Fin 3 → Momentum → ℂ}
    (hF : ∀ i j, HasSymbol (twist β ν (planeRotation e f) (planeRotation e f) i j)
      (midpoint i j) (F i j))
    (hr : ∀ i j, IsScaleRegular 0 (F i j))
    (hp : ∀ k ∈ interior zone, k ≠ 0 → (Matrix.of fun i j => F i j k).PosSemidef)
    (hl : ∀ i, Tendsto (fun t : ℕ => t * spinTwoPoint ν (Pi.single i (t : ℤ))) atTop (𝓝 0)) :
    HasResponse β ν (planeRotation e f) (planeRotation e f) 0 :=
  hasResponse_zero hν hF hr hp
    (fun _ hk h₀ => Vanish.symbol_conserved hν hg (planeRotation_skew e f) hF hk h₀)
    (fun i _ ht s hs => Vanish.layer_le hβ hν hg h i ht s hs)
    fun i => Vanish.tendsto_double (g := fun t => spinTwoPoint ν (Pi.single i (t : ℤ))) (hl i) β

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness
end
