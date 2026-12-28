module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Annulus

/-! Geometry of the short-distance test at the largest enlarged
width. Contracting this width preserves the required clearance and
the normalized shape of the magnetic group. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated

open Heat Heat.Geometry Filter Set

variable {N : ℕ} {s b α R w : ℝ} {x : Table N s}
    {A : Finset (Fin (2*x.n))} {i : Fin (2*x.n)} {k : ℕ}

/-- The group shape is measured in units of its original width
`w`. The first width of the dyadic progression is `2^k * w`. -/
structure Fits (x : Table N s) (A : Finset (Fin (2*x.n))) (i : Fin (2*x.n))
    (k : ℕ) (w R : ℝ) : Prop where
  center : i ∈ A
  pair : ∃ j ∈ A, ∃ l ∈ A, j ≠ l
  small : 0 < w
  shape : ∀ j ∈ A, dist (x.x i) (x.x j) ≤ w/8
  spacing : ∀ j ∈ A, ∀ l ∈ A, j ≠ l → s ^ (-(N:ℝ)) * w ≤ dist (x.x j) (x.x l)
  outer : ∀ j ∉ A, R * (2^k * w) ^ (1/4:ℝ) ≤ dist (x.x i) (x.x j)
  left : R * (2^k * w) ^ (1/4:ℝ) ≤ dist (x.x i) x.left
  right : R * (2^k * w) ^ (1/4:ℝ) ≤ dist (x.x i) x.right

def width (s b : ℝ) : ℝ := s ^ (-(15/2)*b)

theorem width_lower (h : Isolated x.x A s b) (hs : 1 < s) (hb : 0 < b) :
    s ^ (-(N:ℝ)) ≤ width s b := by
  obtain ⟨j,hj,l,hl,hjl⟩ := h.pair
  exact ((x.cutoff j).trans ((x.factors.lower j l hjl).trans (h.inner j hj l hl))).trans
    (Real.rpow_le_rpow_of_exponent_le hs.le (by linarith only [hb]))

theorem width_upper (hs : 1 < s) (ht : (2:ℝ)^k ≤ s ^ (3*b)) :
    2^k * width s b ≤ s ^ (-(9/2)*b) := by
  have hp := zero_lt_one.trans hs
  unfold width
  refine (mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq ?_
  rw [← Real.rpow_add hp]
  ring_nf

theorem fits (h : Isolated x.x A s b) (hi : i ∈ A) (hs : 1 < s) (hb : 0 < b)
    (hf : Far N s) (hx : ‖x.x i‖ ≤ N+2)
    (ht : (2:ℝ)^k ≤ s ^ (3*b)) (h₈ : 8 ≤ s ^ (b/2))
    (hR' : R ≤ s ^ (b/8)) :
    Fits x A i k (width s b) R := by
  have hp := zero_lt_one.trans hs
  have hw : 0 < width s b := Real.rpow_pos_of_pos hp _
  have hsmall : width s b ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hs.le
    (by linarith only [hb])
  have hgap : R * (2^k * width s b) ^ (1/4:ℝ) ≤ s ^ (-b) := by
    refine (mul_le_mul hR' (Real.rpow_le_rpow (by positivity) (width_upper hs ht)
      (by norm_num : (0:ℝ) ≤ 1/4)) (by positivity) (by positivity)).trans_eq ?_
    rw [← Real.rpow_mul hp.le,← Real.rpow_add hp]
    ring_nf
  have hfar : s ^ (-b) ≤ margin N * s :=
    (Real.rpow_le_one_of_one_le_of_nonpos hs.le (neg_nonpos.mpr hb.le)).trans
      ((show (1:ℝ) ≤ N+3 by linarith only [Nat.cast_nonneg (α := ℝ) N]).trans hf)
  have hz : ‖x.x i‖ ≤ N+3 := by linarith only [hx]
  refine ⟨hi,h.pair,hw,fun j hj => ?_,fun j _ l _ hjl => ?_,
    fun j hj => hgap.trans (h.outer i hi j hj),
    hgap.trans (hfar.trans (hf.dist hz x.first.1)),
    hgap.trans (hfar.trans (hf.dist hz x.second.1))⟩
  · refine (h.inner i hi j hj).trans ((le_div_iff₀' (by norm_num : (0:ℝ) < 8)).mpr ?_)
    refine (mul_le_mul_of_nonneg_right h₈ (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hp,width]
    ring_nf
  exact (mul_le_of_le_one_right (by positivity) hsmall).trans
    ((x.cutoff j).trans (x.factors.lower j l hjl))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated
