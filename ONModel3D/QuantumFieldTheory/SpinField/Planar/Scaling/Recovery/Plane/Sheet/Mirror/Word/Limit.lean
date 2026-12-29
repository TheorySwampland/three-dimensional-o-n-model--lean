module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Word.Distant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Word.Route
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Word.Ultra
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Axis.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Reading.Genuine

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Word

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Light.Plane (Whole step step_norm step_vacuum step_positive)
open Time (TestedSpan)
open scoped ComplexInnerProductSpace Real
local notation "Config" => SpinConfiguration 2
local notation "Ω(" v ")" => UniqueCFT.Entropy.Planar.vacuum face (ProbabilityMeasure.toMeasure v)

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
    {j : Fin 3} {b : Bool} {v : Whole ν} {T : Whole ν →L[ℂ] Whole ν}

open Cone.Position (transport offset2 transport_step transport_neg transport_vacuum)
open UniqueCFT.Entropy
open Light.Plane (family count InBox Discrete FiniteReading)
open Light.Ultra (operators sections)
open Assembly (tested_one tested_fixed tested_fixed_star)

variable {i : Fin 2} {K C : ℝ} {k : ℕ}

open Critical Scaling CenterPlane
open Cone.Position (travel)
open Cone.Ray (Beyond count_limit move smooth)
open Light.Ultra (operator vector)
open Light.Plane (rowOn)
open Light.Edge (genuine)
open scoped Topology

variable {a : ℕ → Spacing} {E : Set ℂ} {U : Ultrafilter ℕ}
    {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ} {X : operators Light.Wave.Layer}
    {B : ℕ → Finset Sweep.Site} {m : ℕ → ℤ}
    {c d s D H J : ℝ} {ξ η : sections (family ν)} {p q : ℕ → ℕ}

set_option maxHeartbeats 1000000 in
theorem limit (A : Strip a E)
    (hu : (U : Filter ℕ) ≤ atTop) (ht : Tendsto t U atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (hX : ∀ᶠ n in U, rowOn W X n (B n)) (h1 : ∀ p, ‖X.val p‖ ≤ 1)
    (hsep : ∀ᶠ n in U, OnSide i b (m n) (B n) ∧
      Measurable[observed 2 (half (!b) i.succ (m n))] (A.F n))
    (hc : 0 < c) (hd : 0 < d)
    (hC : 0 < C) (hD : 0 < D)
    (hx : ∀ᶠ n in U, Damped hν b i.succ (m n)
      ((C:ℂ)⁻¹ • (travel hν i b p ξ).val n))
    (hy : ∀ᶠ n in U, Damped hν b i.succ (m n)
      ((D:ℂ)⁻¹ • (travel hν i b q η).val n))
    {f : ℝ → ℝ} (hf : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hshift : ∀ s : ℝ, 0 < s → Tendsto (fun n => error (ν := ν) A n (count t s n)) U (𝓝 (f s))) :
    let L := operator U (Transfer.whole (A.row hν) (A.row_norm hν))
    let T := operator U (genuine ν W X)
    let x := Cone.Ray.move hν U i b p (smooth hν U (count t c) (vector U ξ))
    let y := Cone.Ray.move hν U i b q (smooth hν U (count t d) (vector U η))
    Tendsto (fun s : ℝ =>
      ⟪x,L (smooth hν U (count t s) (T y))⟫ -
      ⟪x,T (smooth hν U (count t s) (L y))⟫) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨H,hH⟩ := (travel hν i b p ξ).property
  obtain ⟨J,hJ⟩ := (travel hν i b q η).property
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
  let L := Transfer.whole (A.row hν) (A.row_norm hν)
  let T := genuine ν W X
  have hlim := ((coefficient_limit hν U i b p q L T (count t c) (count t s) (count t d) ξ η).sub
    (coefficient_limit hν U i b p q T L (count t c) (count t s) (count t d) ξ η)).norm
  have hb := ((hshift s hs).const_mul (C*D)).add
    ((gap_limit hu ht he A hc hd hs).const_mul (2*H*J))
  refine le_of_tendsto_of_tendsto hlim hb ?_
  filter_upwards [hX,hsep,hx,hy,(count_limit ht hc).eventually_gt_atTop 0,
    (count_limit ht hd).eventually_gt_atTop 0,(count_limit ht hs).eventually_gt_atTop 0]
    with n hrow hsep' hx' hy' hl hu' hr
  exact row A hW hrow h1 hsep'.1 hsep'.2 hl hu' hr hC hD (hH n) (hJ n) hx' hy'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Word
end
