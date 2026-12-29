module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Net
public import UniqueCFT.Geometry.Wedge.Dilation
import Mathlib.Tactic.FieldSimp

/-! Rescaling the transverse profile and the two light coordinates together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Scale

open Set Real
open UniqueCFT.Geometry.Wedge
open scoped Pointwise

variable {r : ℝ} {f : Profile}

theorem allowed (hr : 0 < r) (hf : Allowed f) : Allowed (dilation r f) := by
  obtain ⟨⟨k, hk⟩, ⟨_, ⟨b, x, u, hb, rfl⟩, hu⟩⟩ := hf
  refine ⟨⟨r*k, fun y => mul_le_mul_of_nonneg_left (hk _) hr.le⟩,
    ⟨_, ⟨b/r, r*x, r*u, div_pos hb hr, rfl⟩, fun y => ?_⟩⟩
  exact (mul_le_mul_of_nonneg_left (hu (y/r)) hr.le).trans_eq (by
    simp only [parabola]
    field_simp)

private theorem scaled_cover (hr : 0 < r) {p : Point} (hp : 0 < p.1) (z : ℝ) :
    cover (r • p) (r*z) = r * cover p z := by
  simp only [cover,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  field_simp

private theorem scaled_raw (hr : 0 < r) (f : Profile) (p : Point) :
    r • p ∈ raw (dilation r f) ↔ p ∈ raw f := by
  have he : 0 < (r • p).1 ↔ 0 < p.1 := by
    change 0 < r * p.1 ↔ _
    exact mul_pos_iff_of_pos_left hr
  change (0 < (r • p).1 ∧ dilation r f ≤ cover (r • p)) ↔ 0 < p.1 ∧ f ≤ cover p
  rw [he]
  refine and_congr_right fun hp => ?_
  constructor
  · intro h z
    have hh := h (r*z)
    rw [dilation,mul_div_cancel_left₀ _ hr.ne',scaled_cover hr hp] at hh
    exact (mul_le_mul_iff_right₀ hr).mp hh
  · intro h z
    have hu := mul_le_mul_of_nonneg_left (h (z/r)) hr.le
    rw [← scaled_cover hr hp, mul_div_cancel₀ _ hr.ne'] at hu
    exact hu

theorem region_smul (hr : 0 < r) (f : Profile) :
    r • region f = region (dilation r f) := by
  have he : r • raw f = raw (dilation r f) := by
    ext p
    obtain ⟨q,rfl⟩ := (MulAction.surjective₀ hr.ne' : Function.Surjective (r • · : Point → Point)) p
    rw [smul_mem_smul_set_iff₀ hr.ne',scaled_raw hr]
  rw [region,region,← interior_smul₀ hr.ne',he]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem profile (N : Net H) (s : ℝ) (f : Profile) :
    (units N s).cut f = N.cut (dilation (exp s) f) :=
  congrArg N.alg (region_smul (exp_pos s) f)

theorem base (N : Net H) (s : ℝ) : (units N s).cut 0 = N.cut 0 := by
  rw [profile,show dilation (exp s) 0 = 0 from funext fun x => mul_zero _]

end Scale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
