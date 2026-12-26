module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate.Gradient
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate.Measure
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate.Remainder
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Curvature
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Matrix.Result
import Mathlib.Tactic

/-! The chart velocity on the whole replica space, including its values
and the squared Jacobian budget at the interpolated samples. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate

open Transport Linear Set MeasureTheory

variable {ι : Type*} {b s H : ℝ} {d x : ι → ℝ} {c : ℝ → ℝ}
  {g : (ι → ℝ) → ι → ℝ}
local notation "E" => (ι → ℝ)
local notation "P" => ((ι → ℝ) × (ι → ℝ))

def field (b : ℝ) (d : E) (g : E → E) : E → E :=
  velocity (radius b ∘ d) (Coordinate.speed b ∘ d) g

theorem field_apply (b : ℝ) (d : E) (g : E → E) (z : E) (i : ι) :
    field b d g z i = Coordinate.speed b (d i) (z i) * g (decode b d z) i := rfl

variable [Fintype ι] {π : Measure ((ι → ℝ) × (ι → ℝ))}

theorem field_encode (hb : 0 < b) (hx : x ∈ box d) (g : E → E) (i : ι) :
    field b d g (encode b d x) i = clip b (d i) (x i) * g x i := by
  have h := mem_box.mp hx i
  rw [field_apply, decode_encode hb hx, encode_apply, speed_axis hb h,
    clip_eq (Ioo_subset_Icc_self h)]

theorem Gradient.field_bounded (hg : Gradient π c s H g) (hb : 0 < b) (hd : ∀ i, 0 < d i)
    (z : E) (i : ι) : |field b d g z i| ≤ H :=
  (chart hb hd).abs_velocity_le hg.bounded z i

theorem Gradient.field_lipschitz (hg : Gradient π c s H g) (hb : 0 < b)
    (hd : ∀ i, 0 < d i) (hH : 0 ≤ H) : ∃ L, LipschitzWith L (field b d g) :=
  hg.lipschitz_velocity (chart hb hd) hH

/-- The mixer amplitude can be chosen independently of the interpolation parameter and cutoff. -/
theorem Gradient.field_bound (hg : Gradient π c s H g) (hb : 0 < b) (hd : ∀ i, 0 < d i)
    (hs : s ∈ Ioo 0 1) (hH : 0 ≤ H) (hHb : H ≤ 2 * b) :
    FieldBound (field b d g) s (8 * bound) := by
  apply (hg.fieldBound (chart hb hd) hs hH).mono
  refine (mul_le_mul_of_nonneg_left hHb (mul_nonneg (by norm_num) (scale_pos hb).le)).trans_eq ?_
  rw [scale]
  field_simp
  ring

theorem Gradient.field_point (hg : Gradient π c s H g) (hb : 0 < b)
    {z : P} (hz : z ∈ π.support) (hx : point s z ∈ box d) (i : ι) :
    field b d g (encode b d (point s z)) i =
      clip b (d i) (point s z i) * Transport.speed c z i := by
  rw [field_encode hb hx, hg.eq z hz]

theorem ae_point_box {μ ν : Measure E} {p q : E → ℝ} (hp : HasDensity (Icc 0 d) p μ)
    (hq : HasDensity (Icc 0 d) q ν) (hs : s ∈ Icc 0 1) (hπ : IsPlan μ ν π) :
    ∀ᵐ z ∂π, point s z ∈ box d := by
  filter_upwards [hπ.ae_fst hp.ae_interior, hπ.ae_snd hq.ae_interior] with z hz hz'
  exact (convex_Icc (𝕜 := ℝ) (0 : E) d).interior hz hz'
    (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel _ _)

theorem Gradient.field_point_ae (hg : Gradient π c s H g) (hb : 0 < b)
    {μ ν : Measure E} {p q : E → ℝ} (hp : HasDensity (Icc 0 d) p μ)
    (hq : HasDensity (Icc 0 d) q ν) (hs : s ∈ Icc 0 1) (hπ : IsPlan μ ν π) :
    ∀ᵐ z ∂π, ∀ i, field b d g (encode b d (point s z)) i =
      clip b (d i) (point s z i) * Transport.speed c z i := by
  filter_upwards [ae_point_box hp hq hs hπ, Measure.support_mem_ae] with z hx hz
  exact hg.field_point hb hz hx

variable [DecidableEq ι]

theorem hsSq_field_encode_le (hb : 0 < b) (hd : ∀ i, 0 < d i) (hx : x ∈ box d)
    (hg : DifferentiableAt ℝ g x) :
    hsSq (jacobian (field b d g) (encode b d x)) ≤
      2 * hsSq (jac g x) + 2 * (scale b) ^ 2 * ∑ i, g x i ^ 2 := by
  have he : coord (radius b ∘ d) (encode b d x) = x := decode_encode hb hx
  have h := (chart hb hd).hsSq_velocity_le (u := g) (x := encode b d x) (by rwa [he])
  rwa [he, jacobian_eq_jac g] at h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate
