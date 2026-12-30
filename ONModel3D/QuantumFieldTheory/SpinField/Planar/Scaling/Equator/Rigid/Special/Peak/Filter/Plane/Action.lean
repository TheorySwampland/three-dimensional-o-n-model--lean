module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Plane.Mollify
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Plane.Region
import Mathlib.Tactic.NormNum

/-! Apply one smoothing kernel to vectors and to operators by conjugation.
An operator confined to the annulus then produces a jointly smooth
local operator with precisely the averaged vacuum vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Plane

open Filter Set
open UniqueCFT.Geometry.Wedge (Motion Flow conjugate mem_conjugate)
open UniqueCFT.Modular.Inclusion (Ground)
open Radial (Strong moved smooth near)
open Real (exp log)
open scoped Topology ContDiff

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : ℝ → Motion H} {V : Motion H} {l : Flow (Motion H)}
    {A B : H →L[ℂ] H} {x y : H} {s t r b : ℝ}

open MeasureTheory

private theorem strong_product (h : Strong U) :
    Continuous fun p : ℝ × H => U p.1 p.2 := by
  refine continuous_iff_continuousAt.mpr fun ⟨t,w⟩ => ?_
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ha := Metric.tendsto_nhds.mp ((h w).tendsto t) (ε/2) (half_pos hε)
  have hb := Metric.ball_mem_nhds w (half_pos hε)
  filter_upwards [prod_mem_nhds ha hb] with p hp
  calc
    _ ≤ dist (U p.1 p.2) (U p.1 w) + dist (U p.1 w) (U t w) := dist_triangle ..
    _ < ε/2 + ε/2 := add_lt_add (by rw [(U p.1).dist_map]; exact hp.2) hp.1
    _ = ε := add_halves ε

namespace Relations

variable (h : Relations U V l)

include h in
theorem forward : Continuous fun p : Parameter × H => transport U V l p.1 p.2 := by
  have h₁ : Continuous fun p : Parameter × H => opposite U V p.1.2.2 p.2 :=
    (strong_product h.strong_other).comp
      (((continuous_snd.comp continuous_snd).comp continuous_fst).prodMk continuous_snd)
  have h₂ : Continuous fun p : Parameter × H => l p.1.2.1 (opposite U V p.1.2.2 p.2) :=
    (strong_product h.scaling).comp
      (((continuous_fst.comp continuous_snd).comp continuous_fst).prodMk h₁)
  exact (strong_product h.strong).comp ((continuous_fst.comp continuous_fst).prodMk h₂)

include h in
theorem backward (x : H) : Continuous fun g => (transport U V l g).symm x := by
  have hl : Radial.Group l := ⟨l.zero,l.add⟩
  have he (g : Parameter) : (transport U V l g).symm x =
      opposite U V (-g.2.2) (l (-g.2.1) (U (-g.1) x)) := by
    change (opposite U V g.2.2).symm ((l g.2.1).symm ((U g.1).symm x)) = _
    rw [h.group.symm,h.other.symm,hl.symm]
  rw [funext he]
  exact (strong_product h.strong_other).comp
    ((continuous_snd.comp continuous_snd).neg.prodMk ((strong_product h.scaling).comp
      ((continuous_fst.comp continuous_snd).neg.prodMk ((h.strong x).comp continuous_fst.neg))))

def motion : Integrand H where
  value g := (transport U V l g).toLinearIsometry.toContinuousLinearMap
  continuous x := h.forward.comp (continuous_id.prodMk continuous_const)
  bound := 1
  nonnegative := zero_le_one
  uniform g := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]
    exact ((transport U V l g).norm_map v).le

variable [CompleteSpace H]

def conjugation (A : H →L[ℂ] H) : Integrand H where
  value := sweep U V l A
  continuous v := by
    have he (g : Parameter) : sweep U V l A g v =
        transport U V l g (A ((transport U V l g).symm v)) := by
      rw [sweep_eq,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
    rw [funext he]
    exact h.forward.comp (continuous_id.prodMk (A.continuous.comp (h.backward v)))
  bound := ‖A‖
  nonnegative := norm_nonneg A
  uniform g := by
    rw [sweep_eq]
    exact (Radial.moved_norm (U := fun _ => transport U V l g) A 0).le

variable {K : Set Parameter} {f : Parameter → ℝ}
    (hp : Patch K r) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : ∀ q, f q ≠ 0 → q ∈ Metric.ball 0 r)

include hp hs

theorem smooth_motion : ContDiffAt ℝ ∞
    (fun g => (h.motion.value g).comp (h.motion.average hf.continuous hc)) 0 := by
  refine hp.smooth h.motion hf hs fun g hg v => ?_
  rw [ContinuousLinearMap.comp_apply,Integrand.average_apply,← ContinuousLinearMap.integral_comp_comm _
    (h.motion.integrable_average hf.continuous hc v)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  change h.motion.value g (f z • h.motion.value z v) =
    f z • h.motion.value (product g z) v
  by_cases hz : f z = 0
  · rw [hz,zero_smul,map_zero,zero_smul]
  rw [ContinuousLinearMap.map_smul_of_tower]
  exact congrArg (f z • ·) (DFunLike.congr_fun (h.multiply (hp.inside g hg z (hs z hz)).1) v)

theorem smooth_operator (A : H →L[ℂ] H) :
    ContDiffAt ℝ ∞ (sweep U V l ((h.conjugation A).average hf.continuous hc)) 0 := by
  refine hp.smooth (h.conjugation A) hf hs fun g hg v => ?_
  rw [sweep_eq,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,Integrand.average_apply]
  let W := (transport U V l g).toLinearIsometry.toContinuousLinearMap
  let w := (transport U V l g).symm v
  change W (∫ z, f z • (h.conjugation A).value z w) = _
  rw [← W.integral_comp_comm ((h.conjugation A).integrable_average hf.continuous hc w)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  change W (f z • sweep U V l A z w) = f z • sweep U V l A (product g z) v
  by_cases hz : f z = 0
  · rw [hz,zero_smul,map_zero,zero_smul]
  rw [W.map_smul_of_tower,sweep_eq,sweep_eq,← h.multiply (hp.inside g hg z (hs z hz)).1]
  rfl

end Relations

variable [CompleteSpace H] {G : Ground H}

namespace Region

variable (h : Region G U V l)
include h

theorem stationary (g : Parameter) : transport U V l g G.vacuum = G.vacuum := by
  change U _ (l _ (V (U _ (V G.vacuum)))) = _
  rw [h.fixed_flip,h.fixed,h.fixed_flip,h.fixed_scale,h.fixed]

theorem create {K : Set Parameter} (hp : Patch K r) {f : Parameter → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : ∀ q, f q ≠ 0 → q ∈ Metric.ball 0 r)
    (hl : ∀ q, f q ≠ 0 → Placed G V 3 (sweep U V l A q)) {R : ℝ} (hr : 4 ≤ R) :
    ∃ B, Joint G U V l R B ∧ B G.vacuum = h.toRelations.motion.average hf.continuous hc (A G.vacuum) := by
  let F := h.toRelations.conjugation A
  have hm : Placed G V 3 (F.average hf.continuous hc) := by
    refine ⟨F.average_mem hf.continuous hc (fun z hz => (hl z hz).direct),?_⟩
    have he (B : H →L[ℂ] H) : V.conjStarAlgEquiv B = V.conjStarAlgEquiv.symm B := by
      change _ = (V⁻¹).conjStarAlgEquiv B
      rw [h.toRelations.inverted]
    rw [he,← mem_conjugate]
    refine F.average_mem hf.continuous hc fun z hz => ?_
    rw [mem_conjugate,← he]
    exact (hl z hz).inverse
  refine ⟨_,h.joint hm (by norm_num) (lt_of_lt_of_le (by norm_num : (3:ℝ) < 4) hr)
    (h.toRelations.smooth_operator hp hf hc hs A),?_⟩
  rw [Integrand.average_apply,Integrand.average_apply]
  refine integral_congr_ae (.of_forall fun z => ?_)
  change f z • sweep U V l A z G.vacuum = f z • transport U V l z (A G.vacuum)
  have he : (transport U V l z).symm G.vacuum = G.vacuum := by
    rw [LinearIsometryEquiv.symm_apply_eq]
    exact (h.stationary z).symm
  rw [sweep_eq,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,he]

end Region

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Plane
end
