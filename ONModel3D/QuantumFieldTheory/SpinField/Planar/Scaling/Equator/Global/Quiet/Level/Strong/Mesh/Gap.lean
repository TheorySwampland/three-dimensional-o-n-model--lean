module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Actual.Screened
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Place
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! On the latitude patch the two opposite quarter arcs stay apart
by a uniform amount. The radial pair has the same property. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong

open Set Metric Real UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Loop (patch)
open Loop.Ratio (radius)
open Physical (north south thickness core hull)

variable {K L b c s κ : ℝ} {A B D E : Set ℂ} {z : ℝ × ℝ}

theorem Gap.mono (h : Gap K b A B) (hd : D ⊆ A) (he : E ⊆ B) : Gap K b D E :=
  ⟨fun x hx => h.near x (hd hx),fun x hx y hy => h.far x (hd hx) y (he hy)⟩

theorem Gap.scaled (h : Gap K b A B) (hs : 0 < s) (hl : s*K ≤ L) (hc : c ≤ s*b) :
    Gap L c (magnify s A) (magnify s B) := by
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    rw [norm_smul,Real.norm_of_nonneg hs.le]
    exact (mul_le_mul_of_nonneg_left (h.near _ hx) hs.le).trans hl
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg hs.le,← dist_eq_norm]
  refine (mul_le_mul_of_nonneg_left hc zero_le_two).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.far x hx y hy) hs.le

theorem orbit_bounds (hz : z ∈ patch) : 1/2 ≤ orbit z ∧ orbit z ≤ 4 := by
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hz
  have ht : |z.1 - π / 2| ≤ 1/50 := abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩
  have hs := (abs_le.mp (abs_sin_sub_sin_le z.1 (π / 2))).1
  rw [sin_pi_div_two] at hs
  have hc : -(1/50) ≤ cos z.1 := by
    have h := (abs_le.mp (abs_sin_le_abs (x := π/2 - z.1))).1
    rw [sin_pi_div_two_sub,abs_sub_comm] at h
    exact (neg_le_neg ht).trans h
  have hq := pow_le_pow_left₀ (by linarith only [h₃] : 0 ≤ z.2) h₄.le 2
  have hd : 3/4 ≤ cos z.2 + cos z.1 := by
    linarith only [hc,hq,one_sub_sq_div_two_le_cos (x := z.2)]
  have hd' : 0 < cos z.2 + cos z.1 := by linarith only [hd]
  rw [orbit,le_div_iff₀ hd',div_le_iff₀ hd']
  exact ⟨by linarith only [hs,ht,cos_le_one z.2,cos_le_one z.1],
    by linarith only [sin_le_one z.1,hd]⟩

theorem thickness_bounds (hκ : κ ∈ Ioo (1:ℝ) 2) : 1/3 < thickness κ ∧ thickness κ < 1/2 := by
  have hp : 2 < κ+1 := by linarith only [hκ.1]
  exact ⟨one_div_lt_one_div_of_lt (zero_lt_two.trans hp) (by linarith only [hκ.2]),
    one_div_lt_one_div_of_lt zero_lt_two hp⟩

private theorem quarter_base (hκ : κ ∈ Ioo (1:ℝ) 2) :
    Gap 12 (1/80) (north κ) (south κ) := by
  let r := thickness κ
  have ht : r < 1/2 := (thickness_bounds hκ).2
  have he : (1-r)+r = 1 := sub_add_cancel 1 r
  have hd : 0 < (1-r)+r := by rw [he]; exact zero_lt_one
  have hr : r ≤ 2*(1-r) := by linarith only [ht]
  have hn : north κ = loopQuarter (1-r) r 1 := by
    rw [north,Physical.arc,ArcLoop.region,loopQuarter,he,ArcLoop.path₀ zero_lt_one]
  have hs : south κ = loopQuarter (1-r) r (-1) := by
    rw [south,Physical.arc,ArcLoop.region,loopQuarter,he,ArcLoop.path₂ zero_lt_one]
  rw [hn,hs]
  have hi := LoopQuarter.inside hd hr
  have ho := LoopQuarter.outside hd hr
  rw [he] at hi ho
  constructor
  · intro x hx
    have ha := mem_ball.mp (hi hx)
    have hb : ‖LoopQuarter.center 1‖ ≤ 6 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      norm_num [LoopQuarter.center]
    rw [← dist_zero_right] at hb ⊢
    linarith only [ha,hb,dist_triangle x (LoopQuarter.center 1) 0]
  intro x hx y hy
  have hb := le_of_not_gt (mt mem_ball.mpr (Set.disjoint_left.mp ho hy))
  have ha := mem_ball.mp (hi hx)
  rw [dist_comm x y]
  linarith only [ha,hb,dist_triangle y x (LoopQuarter.center 1)]

private theorem ring_base (hκ : κ ∈ Ioo (1:ℝ) 2) :
    Gap 12 (1/80) (core κ) (hull κ)ᶜ := by
  have ht := (thickness_bounds hκ).1
  constructor
  · intro x hx
    rw [← dist_zero_right]
    linarith only [mem_ball.mp hx,ht]
  intro x hx y hy
  have hy' : 1 + thickness κ ≤ dist y 0 := le_of_not_gt (mt mem_ball.mpr hy)
  rw [dist_comm x y]
  linarith only [mem_ball.mp hx,hy',dist_triangle y x 0,ht]

private theorem Gap.at_orbit (h : Gap 12 (1/80) A B) (hz : z ∈ patch)
    (hk : 48 ≤ K) (hb : b ≤ 1/200) :
    Gap K b (magnify (orbit z) A) (magnify (orbit z) B) :=
  h.scaled (orbit_pos hz) (by linarith only [hk,(orbit_bounds hz).2])
    (by linarith only [hb,(orbit_bounds hz).1])

theorem quarter_gap (hz : z ∈ patch) (hk : 48 ≤ K) (hb : b ≤ 1/200) :
    Gap K b (magnify (orbit z) (north (radius z))) (magnify (orbit z) (south (radius z))) :=
  (quarter_base (ratio_mem hz)).at_orbit hz hk hb

theorem ring_gap (hz : z ∈ patch) (hk : 48 ≤ K) (hb : b ≤ 1/200) :
    Gap K b (magnify (orbit z) (core (radius z)))
      (closure (magnify (orbit z) (hull (radius z))))ᶜ := by
  refine ((ring_base (ratio_mem hz)).at_orbit hz hk hb).mono Set.Subset.rfl ?_
  intro y hy
  have he := smul_inv_smul₀ (orbit_pos hz).ne' y
  exact ⟨(orbit z)⁻¹ • y,fun h => hy (subset_closure ⟨_,h,he⟩),he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong
end
