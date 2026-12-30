module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Narrow.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Word.Distant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Neighbour.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Word.Route

/-! For a damped pair of words on the far side of the cut,
the two orders differ by the translation error and the cost of
trimming the endpoint gaps. The bound persists at infinite depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Narrow

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open StatisticalMechanics (shift)
open StatisticalMechanics.CenterPlane (observed)
open Equator.Loop.Time
open Equator.Loop.Time.Light
open Light.Ultra (operators)
open UniqueCFT.Entropy
open Recovery.Plane.Sheet (Strip)
open Recovery.Plane.Sheet.Mirror (OnSide half)
open Recovery.Plane.Sheet.Mirror.Word (error)
open Recovery.Plane.Sheet.Mirror.Gap (coefficient)
open Recovery.Plane.Sheet.Mirror.Time (SlabRead)
open Surface.Plane (Whole step step_norm step_positive)
open Surface.Plane.Speed.Mirror.Word (Prepared Damped prepare delay)
open Surface.Plane.Speed.Mirror.Assembly (tested_one tested_fixed)
open scoped ComplexInnerProductSpace Real
open scoped Topology

variable {β : Band} {j : Fin 3} {b : Bool} {m : ℤ} {v : Whole β}
    {T : Whole β →L[ℂ] Whole β} {i : Fin 2} {C : ℝ}

theorem extend (hj : j ≠ 0) (h : Surface.Plane.Speed.Mirror.Time.Tested β b j m 1)
    (hv : Damped β b j m v) (k : ℕ) : Prepared β b j m ((step β ^ k) v) := by
  by_cases hk : k = 0
  · rw [hk,pow_zero]
    exact prepare hj h hv
  exact prepare hj h (delay hj h hv (Nat.pos_of_ne_zero hk))

theorem shift_power (β : Band) (k : ℕ) (x y : Whole β) :
    ⟪x,(step β ^ k) y⟫ = ⟪(step β ^ k) x,y⟫ := by
  have he : (step β ^ k).adjoint = step β ^ k := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact (step_positive β).isSelfAdjoint.pow k
  exact (ContinuousLinearMap.adjoint_inner_left (step β ^ k) y x).symm.trans
    (congrArg (fun A : Whole β →L[ℂ] Whole β => ⟪A x,y⟫) he)

theorem padded {B : Finset Sweep.Site} {x y : Whole β}
    (hx : Prepared β b i.succ m x) (hy : Prepared β b i.succ m y)
    (hT : Surface.Plane.Edge.Fixed β B 1 T) (hB : OnSide i b m B)
    {l r w : ℕ} (hl : 0 < l) (hr : 0 < r) (D : SlabRead (2*w))
    (hD : Measurable[observed 2 (half (!b) i.succ m)] D.value) :
    let L := slab β (2*w) D.value D.measurable D.bound
    ‖coefficient (step β) L T l r (l+r+w) x y -
      coefficient (step β) T L (l+r+w) r l x y‖ ≤
      √(∫ σ, |D.value σ - D.value (shift (Pi.single 0 (4*r+2*w:ℕ)) σ)|^2 ∂(XY.freeState β).toMeasure) := by
  have hz : Surface.Plane.Speed.Mirror.Time.Tested β b i.succ m T := by
    simpa only [Complex.ofReal_one,inv_one,one_smul] using
      tested_fixed β hT zero_lt_one b i.succ_ne_zero m hB
  obtain ⟨_,A,_,⟨a⟩,rfl⟩ := hx
  obtain ⟨_,Y,⟨e⟩,_,rfl⟩ := hy
  have h := padded_span_compare i.succ_ne_zero a hz.toTestedSpan e hl hr D D hD hD
  have had : (star A).adjoint = A := by
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_adjoint]
  simpa only [had,shift_power,Nat.add_zero,coefficient] using h

variable {a : ℕ → Spacing} {E : Set ℂ} (A : Strip a E)

theorem strip_padded (n : ℕ) {B : Finset Sweep.Site} {x y : Whole β}
    (hx : Prepared β b i.succ m x) (hy : Prepared β b i.succ m y)
    (hT : Surface.Plane.Edge.Fixed β B 1 T) (hB : OnSide i b m B)
    {l r : ℕ} (hl : 0 < l) (hr : 0 < r)
    (hD : Measurable[observed 2 (half (!b) i.succ m)] (A.F n)) :
    ‖coefficient (step β) (row β A n) T l r (l+r+A.w n/2) x y -
      coefficient (step β) T (row β A n) (l+r+A.w n/2) r l x y‖ ≤
      error (ν := XY.freeState β) A n r := by
  have hw : A.w n = 2*(A.w n/2) := by
    obtain ⟨k,hk⟩ := A.even n
    omega
  have h (w : ℕ) (D : SlabRead w) (he : w = 2*(A.w n/2))
      (hm : Measurable[observed 2 (half (!b) i.succ m)] D.value) :
      let L := slab β w D.value D.measurable D.bound
      ‖coefficient (step β) L T l r (l+r+A.w n/2) x y -
        coefficient (step β) T L (l+r+A.w n/2) r l x y‖ ≤
        √(∫ σ, |D.value σ - D.value (shift (Pi.single 0 (4*r+w:ℕ)) σ)|^2 ∂(XY.freeState β).toMeasure) := by
    subst w
    exact padded hx hy hT hB hl hr D hm
  exact h _ (Recovery.Plane.Sheet.Mirror.Word.read A n) hw hD

section Weak

set_option maxHeartbeats 900000 in
/-- A common bound on both-order coefficient differences of fixed-depth
contractions passes to the weak row limit. -/
theorem row_bound (β : Band) {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) {B : Finset Sweep.Site}
    {X : Ultra.operators Wave.Layer} {n : ℕ} (hX : Light.Plane.rowOn W X n B)
    (h1 : ∀ p, ‖X.val p‖ ≤ 1) {L : Whole β →L[ℂ] Whole β} {l r u : ℕ}
    {x y : Whole β} {R : ℝ}
    (h : ∀ T, Surface.Plane.Edge.Fixed β B 1 T →
      ‖Recovery.Plane.Sheet.Mirror.Gap.coefficient (step β) L T l r u x y - Recovery.Plane.Sheet.Mirror.Gap.coefficient (step β) T L l r u x y‖ ≤ R) :
    ‖Recovery.Plane.Sheet.Mirror.Gap.coefficient (step β) L (Surface.Plane.Edge.rowWeak β W n X) l r u x y -
      Recovery.Plane.Sheet.Mirror.Gap.coefficient (step β) (Surface.Plane.Edge.rowWeak β W n X) L l r u x y‖ ≤ R := by
  obtain ⟨T, hT, htrunc⟩ := Surface.Plane.Edge.truncations β hW hX h1
  have hw := Surface.Plane.Edge.truncated_weak β hW h1 htrunc (fun d => Surface.Plane.Edge.Fixed.bound β (hT d))
  let A := step β
  have hLT := hw ((A ^ r).adjoint (L.adjoint ((A ^ l) x))) ((A ^ u) y)
  simp only [ContinuousLinearMap.adjoint_inner_left] at hLT
  have hTL := hw ((A ^ l) x) ((A ^ r) (L ((A ^ u) y)))
  have hdiff : Tendsto (fun d => ‖Recovery.Plane.Sheet.Mirror.Gap.coefficient A L (T d) l r u x y -
      Recovery.Plane.Sheet.Mirror.Gap.coefficient A (T d) L l r u x y‖) atTop
      (𝓝 ‖Recovery.Plane.Sheet.Mirror.Gap.coefficient A L (Surface.Plane.Edge.rowWeak β W n X) l r u x y -
        Recovery.Plane.Sheet.Mirror.Gap.coefficient A (Surface.Plane.Edge.rowWeak β W n X) L l r u x y‖) :=
    (hLT.sub hTL).norm
  exact le_of_tendsto hdiff (.of_forall fun d => h (T d) (hT d))

end Weak

variable {W : Ultrafilter (ℕ × ℕ)} {X : operators Light.Wave.Layer}

theorem matrix {n : ℕ} {B : Finset Sweep.Site}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (hX : Light.Plane.rowOn W X n B) (h1 : ∀ p, ‖X.val p‖ ≤ 1)
    (hB : OnSide i b m B)
    (hD : Measurable[observed 2 (half (!b) i.succ m)] (A.F n))
    {l r u : ℕ} (hl : 0 < l) (hu : 0 < u) (hr : 0 < r)
    {x y : Whole β} {D H J : ℝ} (hC : 0 < C) (hd : 0 < D) (hx : ‖x‖ ≤ H) (hy : ‖y‖ ≤ J)
    (hx' : Damped β b i.succ m ((C:ℂ)⁻¹ • x))
    (hy' : Damped β b i.succ m ((D:ℂ)⁻¹ • y)) :
    let T := Surface.Plane.Edge.rowWeak β W n X
    ‖coefficient (step β) (row β A n) T l r u x y -
      coefficient (step β) T (row β A n) l r u x y‖ ≤
      C*D*error (ν := XY.freeState β) A n r + 2*H*J*(((r+A.w n/2:ℕ):ℝ)/(min l u:ℕ)) := by
  refine row_bound β hW hX h1 fun T hT => ?_
  refine Recovery.Plane.Sheet.Mirror.Gap.route (r := r) (w := A.w n/2) (R := error (ν := XY.freeState β) A n r) (step_positive β) (step_norm β) (row_norm β A n)
    (Surface.Plane.Edge.Fixed.bound β hT) hl hu hC hd hx hy ?_
  let one := tested_one β b i.succ_ne_zero m
  exact strip_padded A n (extend i.succ_ne_zero one hx' (l-min l u))
    (extend i.succ_ne_zero one hy' (u-min l u)) hT hB (lt_min hl hu) hr hD

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Narrow
end
