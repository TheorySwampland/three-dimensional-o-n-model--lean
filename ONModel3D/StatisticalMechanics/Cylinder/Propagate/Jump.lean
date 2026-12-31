module

public import ONModel3D.StatisticalMechanics.Cylinder.Propagate.Weight
public import ONModel3D.StatisticalMechanics.Cylinder.Propagate.Calibration
import ONModel3D.StatisticalMechanics.Cylinder.Pole.Bound
import ONModel3D.StatisticalMechanics.Cylinder.Skew.Window
import ONModel3D.StatisticalMechanics.Cylinder.Shape.Drive
import Mathlib.Tactic

/-! Test the high-field expansion on one fixed nonzero wave. Its difference
from the zero mode has an extra power of decay under the Riccati equation.
This estimates the change of the measured stiffness over a factor of four. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Propagate

open Filter Shape
open Excess (upper upper_pos upper_far)
open Stiffness.Slab (fieldStiffness fieldStiffness_nonneg)

variable {N L : ℕ+} {M : ℕ} [NeZero M] {β ρ m d : ℝ}

private theorem jump_bound {a b x y p C B r : ℝ} (hp : 0 < p)
    (hx : |x - p*a| ≤ C*r) (hy : |y - p*b| ≤ C*r) (he : |x-y| ≤ B*r) :
    |a-b| ≤ (2*C+B)/p*r := by
  rw [div_mul_eq_mul_div,le_div_iff₀' hp,← abs_of_pos hp,← abs_mul]
  rw [abs_le] at hx hy he ⊢
  constructor <;> linarith

theorem calibration (hN : 2 ≤ N.val) (hβ : 0 < β) (hρ : 0 < ρ) (hm : 0 < m)
    (hd : 0 < d) (hd' : d < 1/1000) (he : Expansion N β ρ m M d)
    (hn : Normalized N β ρ m M d) (hb : BulkLimit N β ρ) :
    Calibrated N β ρ m d := by
  let k : Frequency := (1,0)
  have hh : height k = 1 := by norm_num [height,k]
  have hw : 0 < wave M k := by
    have := NeZero.pos M
    norm_num [wave,k]
    positivity
  let p := wave M k / ρ
  have hp : 0 < p := div_pos hw hρ
  obtain ⟨C,hC,hc⟩ := he
  obtain ⟨A,hA,ha⟩ := hn
  let B := C + p*β
  refine calibrated hρ hm hd hd' hb ⟨(2*C+(32*B^2+4*A))/p,by positivity,?_⟩
  filter_upwards [hc,ha,(upper_far hd).eventually_ge_atTop 2,
    Skew.width_limit.eventually (eventually_gt_atTop (height k*2))] with L hcL haL hT hk j hj x hx
  let s (k : Frequency) (y : ℝ) := scaledSpectrum N L β ρ m M y j k
  let F (y : ℝ) := y^2 * (s 0 y - s k y)
  let H (y : ℝ) := fieldStiffness β 0 j (Shape.field L ρ m y)
  have hF (y) (hy : y ∈ Set.Icc (upper d L / 4) (upper d L)) :
      |F y - p * H y| ≤ C * (L.val:ℝ)^(-d/2) := by
    simpa only [hh,one_pow,mul_one] using hcL y hy j hj k
  have hT₀ := upper_pos d L
  refine jump_bound hp (hF _ ⟨by linarith,le_rfl⟩) (hF x hx) ?_
  refine le_trans (gap_change (f := F) (B := B)
    (E := A * (L.val:ℝ)^(-(1/100):ℝ)) hT₀ hx (by positivity) ?_)
      (rate_le L hd' hd hA.le)
  intro y hy
  have hy₀ := lt_of_lt_of_le (by positivity : 0 < upper d L / 4) hy.1
  have hfield := field_pos L hρ hm hy₀
  have hH : 0 ≤ H y := fieldStiffness_nonneg hN hj.symm hβ hfield
  have hH' : H y ≤ β := Pole.fieldStiffness_le hN hj.symm hβ hfield
  have hu : (L.val:ℝ)^(-d/2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast L.pos) (by linarith)
  have hB : |F y| ≤ B := by
    have h₁ := (hF y hy).trans (mul_le_of_le_one_right hC.le hu)
    have h₂ := mul_le_mul_of_nonneg_left hH' hp.le
    have h₃ := mul_nonneg hp.le hH
    unfold B
    rw [abs_le] at h₁ ⊢
    constructor <;> linarith only [h₁,h₂,h₃]
  obtain ⟨hu₀,_,ha'⟩ := haL y (last_interval hT hy)
  obtain ⟨_,_,v,hv,hev⟩ := ha' j hj 0 (fundamental_zero L M)
  obtain ⟨_,_,z,hz,hez⟩ := ha' j hj k (fundamental_of_height (NeZero.pos M) hk)
  exact gap_slope hy₀ hu₀ (origin L β hρ hm M hy₀ hj) hv hz hev hez hB

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Propagate
