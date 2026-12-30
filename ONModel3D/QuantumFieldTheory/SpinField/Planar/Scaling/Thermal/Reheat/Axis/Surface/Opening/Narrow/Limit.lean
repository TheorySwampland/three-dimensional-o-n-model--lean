module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Narrow.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Axis.Scale

/-! Take the two-order comparison through both limits.
The intervening heat gap tends to zero after the ultralimit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Narrow

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open StatisticalMechanics.CenterPlane (observed)
open Equator.Loop.Time Equator.Loop.Time.Light
open Ultra (operator vector operators sections)
open Light.Plane (count rowOn)
open UniqueCFT.Entropy
open Surface.Plane (family wholePower step)
open Surface.Plane.Edge (genuine)
open Surface.Plane.Speed.Mirror.Word (Damped)
open Surface.Plane.Cone.Position (travel)
open Surface.Plane.Cone.Ray (smooth)
open Recovery.Plane.Sheet (Strip)
open Recovery.Plane.Sheet.Mirror (OnSide half gap_limit)
open Recovery.Plane.Sheet.Mirror.Word (error)
open Recovery.Plane.Cone.Ray (count_limit)
open scoped ComplexInnerProductSpace
open scoped Topology

set_option maxHeartbeats 900000 in
/-- The finite-row coefficient converges to the matrix element of the
ultraproduct actions, with spatial moves commuting past the endpoint smoothing. -/
theorem coefficient_limit (χ : ℕ → Band) (U : Ultrafilter ℕ)
    (i : Fin 2) (b : Bool) (p q : ℕ → ℕ) (L T : Ultra.operators (Surface.Plane.family χ))
    (l r u : ℕ → ℕ) (ξ η : Ultra.sections (Surface.Plane.family χ)) :
    Tendsto (fun n => Recovery.Plane.Sheet.Mirror.Gap.coefficient (step (χ n)) (L.val n) (T.val n) (l n) (r n) (u n)
      ((Surface.Plane.Cone.Position.travel χ i b p ξ).val n) ((Surface.Plane.Cone.Position.travel χ i b q η).val n)) U
      (𝓝 ⟪Surface.Plane.Cone.Ray.move χ U i b p (Surface.Plane.Cone.Ray.smooth χ U l (Ultra.vector U ξ)),
        Ultra.operator U L (Surface.Plane.Cone.Ray.smooth χ U r (Ultra.operator U T
          (Surface.Plane.Cone.Ray.move χ U i b q (Surface.Plane.Cone.Ray.smooth χ U u (Ultra.vector U η)))))⟫) := by
  let heat (k : ℕ → ℕ) : Ultra.operators (Surface.Plane.family χ) := wholePower χ k
  have heat_vector (k : ℕ → ℕ) (z : Ultra.sections (Surface.Plane.family χ)) :
      Ultra.vector U (Ultra.act (heat k) z) = Surface.Plane.Cone.Ray.smooth χ U k (Ultra.vector U z) :=
    (Ultra.operator_vector U (heat k) z).symm
  have moved_heat (d k : ℕ → ℕ) (z : Ultra.sections (Surface.Plane.family χ)) :
      Ultra.vector U (Ultra.act (heat k) (Surface.Plane.Cone.Position.travel χ i b d z)) =
        Surface.Plane.Cone.Ray.move χ U i b d (Surface.Plane.Cone.Ray.smooth χ U k (Ultra.vector U z)) := by
    rw [heat_vector, ← Surface.Plane.Cone.Position.move_vector]
    exact congrArg (fun S : Surface.Plane.Cone.Ray.Ambient χ U →L[ℂ] Surface.Plane.Cone.Ray.Ambient χ U => S (Ultra.vector U z))
      (Surface.Plane.Cone.Ray.move_smooth χ U i b d k).eq.symm
  let left := Ultra.act (heat l) (Surface.Plane.Cone.Position.travel χ i b p ξ)
  let right := Ultra.act L (Ultra.act (heat r) (Ultra.act T
    (Ultra.act (heat u) (Surface.Plane.Cone.Position.travel χ i b q η))))
  have hright : Ultra.vector U right =
      Ultra.operator U L (Surface.Plane.Cone.Ray.smooth χ U r (Ultra.operator U T
        (Surface.Plane.Cone.Ray.move χ U i b q (Surface.Plane.Cone.Ray.smooth χ U u (Ultra.vector U η))))) := by
    dsimp only [right]
    rw [← Ultra.operator_vector U L, heat_vector, ← Ultra.operator_vector U T, moved_heat]
  have h := Ultra.inner_vector U left right
  rw [hright, show Ultra.vector U left = _ from moved_heat p l ξ] at h
  exact h

def rows (χ : ℕ → Band) {a : ℕ → Spacing} {E : Set ℂ} (A : Strip a E) : operators (Surface.Plane.family χ) :=
  ⟨fun n => row (χ n) A n,1,fun n => row_norm (χ n) A n⟩

variable {χ : ℕ → Band} {i : Fin 2} {b : Bool} {C : ℝ}
variable {a : ℕ → Spacing} {E : Set ℂ} {U : Ultrafilter ℕ}
    {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ} {X : operators Light.Wave.Layer}
    {B : ℕ → Finset Sweep.Site} {m : ℕ → ℤ}
    {c d s D H J : ℝ} {ξ η : sections (Surface.Plane.family χ)} {p q : ℕ → ℕ}

set_option maxHeartbeats 1000000 in
theorem order_limit (A : Strip a E)
    (hu : (U : Filter ℕ) ≤ atTop) (ht : Tendsto t U atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (hX : ∀ᶠ n in U, rowOn W X n (B n)) (h1 : ∀ p, ‖X.val p‖ ≤ 1)
    (hsep : ∀ᶠ n in U, OnSide i b (m n) (B n) ∧
      Measurable[observed 2 (half (!b) i.succ (m n))] (A.F n))
    (hc : 0 < c) (hd : 0 < d)
    (hC : 0 < C) (hD : 0 < D)
    (hx : ∀ᶠ n in U, Damped (χ n) b i.succ (m n)
      ((C:ℂ)⁻¹ • (travel χ i b p ξ).val n))
    (hy : ∀ᶠ n in U, Damped (χ n) b i.succ (m n)
      ((D:ℂ)⁻¹ • (travel χ i b q η).val n))
    {f : ℝ → ℝ} (hf : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hshift : ∀ s : ℝ, 0 < s → Tendsto (fun n => error (ν := XY.freeState (χ n)) A n (count t s n)) U (𝓝 (f s))) :
    let L := operator U (rows χ A)
    let T := operator U (genuine χ W X)
    let x := Surface.Plane.Cone.Ray.move χ U i b p (smooth χ U (count t c) (vector U ξ))
    let y := Surface.Plane.Cone.Ray.move χ U i b q (smooth χ U (count t d) (vector U η))
    Tendsto (fun s : ℝ =>
      ⟪x,L (smooth χ U (count t s) (T y))⟫ -
      ⟪x,T (smooth χ U (count t s) (L y))⟫) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨H,hH⟩ := (travel χ i b p ξ).property
  obtain ⟨J,hJ⟩ := (travel χ i b q η).property
  have hz : Tendsto (fun s : ℝ => C*D*f s + 2*H*J*(s/min c d)) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_div,mul_zero,zero_add] using
      (hf.const_mul (C*D)).add ((hi.div_const (min c d)).const_mul (2*H*J))

  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ?_ hz)
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 0 < s at hs
  rw [sub_zero]
  let L := rows χ A
  let T := genuine χ W X
  have hlim := ((coefficient_limit χ U i b p q L T (count t c) (count t s) (count t d) ξ η).sub
    (coefficient_limit χ U i b p q T L (count t c) (count t s) (count t d) ξ η)).norm
  have hb := ((hshift s hs).const_mul (C*D)).add
    ((gap_limit hu ht he A hc hd hs).const_mul (2*H*J))
  refine le_of_tendsto_of_tendsto hlim hb ?_
  filter_upwards [hX,hsep,hx,hy,(count_limit ht hc).eventually_gt_atTop 0,
    (count_limit ht hd).eventually_gt_atTop 0,(count_limit ht hs).eventually_gt_atTop 0]
    with n hrow hsep' hx' hy' hl hu' hr
  exact matrix A hW hrow h1 hsep'.1 hsep'.2 hl hu' hr hC hD (hH n) (hJ n) hx' hy'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Narrow
end
