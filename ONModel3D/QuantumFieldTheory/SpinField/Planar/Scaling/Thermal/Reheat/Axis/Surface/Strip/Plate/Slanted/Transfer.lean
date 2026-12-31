module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate.Slanted.Straight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Tilt.Repeat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Tilt.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Spectrum.Trace
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Tactic.Ring

/-! # The reflected transfer norm of an angled quantum plate -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate

open Equator.Loop.Time
open Light.Slab
open Light.Slab.Plate (Slanted wide Transverse Horizontal)
open Light.Slab.Plate (total)
open Light.Slab.Plate.Slanted (Fits FullPath frame ordinaryStart transverseStart)
open Matrix
open Chess (openPath)
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator
open Light.Slab.Tilt (Layer shear)
namespace Slanted

variable (β : Length.Band) {n : ℕ} {b : ℕ+} {h R : ℕ} {ι : Type*}
  {S : Finset ι} {F : ι → Slanted n}

/-- The ordinary integral computes the full Gram power, including all
copies in both time centers and the two opposite normal directions. -/
theorem Fits.repeated (hf : Fits S F b h R) (T : ℕ+) (hr : 2 ≤ R)
    (p : ℕ) (hp : 0 < p) (he : Even p) (hlen : p*h = T.val) (τ : ℤ) :
    let A := openPath (Strip.Tilt.halfMap β n T b) h (fun x => ∏ i ∈ S, observe β (F i) T b h τ x)
    ((A*Aᴴ)^p).trace = total (Strip.Tilt.drifting β n (wide T) b)
      (fun x => ∏ i ∈ S, ∏ k : Fin p, part β (F i) T h R τ k.val x) := by
  have hh : 0 < h := by
    by_contra! ho
    rw [show h = 0 by omega,mul_zero] at hlen
    exact T.pos.ne hlen
  refine Eq.trans (Strip.Tilt.repeat_trace β n T b h p hp hh hlen
    (fun x => ∏ i ∈ S, observe β (F i) T b h τ x)) ?_
  unfold total
  symm
  refine Fintype.sum_equiv (shear n T (wide T) b) _ _ fun x => ?_
  refine congrArg₂ (· * ·) (Strip.Tilt.shear_path β n T (wide T) b x).symm ?_
  simp only [Tilt.repeatMark,star_prod,← Finset.prod_mul_distrib]
  symm
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i hi => ?_
  obtain ⟨e,he'⟩ := (F i).align (h := h) (T := T) τ hp he hlen
  refine Fintype.prod_equiv e _ _ fun k => ?_
  erw [native_observe β (F i) (he' k) hr (hf.lag i hi) (hf.inside i hi) x,
    reflected_observe β (F i) (he' k) hr (hf.lag i hi) (hf.inside i hi) x]
  rfl

/-- A single angular plate has operator norm at most its volume
allowance, uniformly over all separated inscribed quantum events. -/
theorem Fits.open_bound (hf : Fits S F b h R) (T : ℕ+) (hr : 2 ≤ R)
    (hh : 32*R ≤ h) (hT : 2*h ≤ T.val) (p : ℕ) (hp : 0 < p)
    (he : Even p) (hlen : p*h = T.val) (τ : ℤ)
    {r N : ℕ} {a : ℝ} (hr₀ : 0 < r) (hrR : r ≤ R) (price : Strip.Band.Price β n r N a)
    (hb : r ≤ b.val) (hbN : b.val ≤ N) (hwideN : 2*T.val ≤ N) :
    ‖openPath (Strip.Tilt.halfMap β n T b) h (fun x => ∏ i ∈ S, observe β (F i) T b h τ x)‖ ≤
      Real.exp (h*(T.val*(b.val*a))) := by
  let A := openPath (Strip.Tilt.halfMap β n T b) h (fun x => ∏ i ∈ S, observe β (F i) T b h τ x)
  have hx := Spectrum.trace_pow_lower (Matrix.posSemidef_self_mul_conjTranspose A) hp
  rw [← Matrix.star_eq_conjTranspose,CStarRing.norm_self_mul_star,← pow_two] at hx
  have hy := Fits.straight_bound β hf T hr hh hT p hp hlen τ hr₀ hrR price hb hbN hwideN
  have ha : ‖((A*Aᴴ)^p).trace‖ ≤ Real.exp (T.val*((wide T).val*(b.val*a))) := by
    rw [show ((A*Aᴴ)^p).trace = _ from Fits.repeated β hf T hr p hp he hlen τ]
    exact hy
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le (show 2*p ≠ 0 by omega)).mp ?_
  rw [pow_mul,← Real.exp_natCast_mul]
  refine hx.trans ((Complex.re_le_norm _).trans (ha.trans_eq ?_))
  congr 1
  change (T.val:ℝ)*(((2*T.val:ℕ):ℝ)*(b.val*a)) = _
  rw [← hlen]
  push_cast
  ring

end Slanted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate
end
