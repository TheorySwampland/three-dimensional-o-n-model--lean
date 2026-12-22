module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Layer.Coarse
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Local.Region

/-! An actual cone shell centered at the old endpoint. Its direction uses the gradient already fixed at the parent entrance, and the height comparison applies to a neighborhood of the full shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long

open Budget MeasureTheory Filter
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height
open Height.Wave hiding Table
open Height.Experiment
open scoped ENNReal Topology
namespace Layer

variable {p : Layer} {j h t u : ℕ} {b y z : Site} {x : Space}
    {ω : Table} {I : Type} {loc : I → Site} {w : List I}
variable {c : ℝ}

def cone (p : Layer) (c : ℝ) (t : ℕ) (ω : Table) (b y : Site) : Prop :=
  p.size t ≤ ‖point y-point b‖ ∧ ‖point y-point b‖ < 2*p.size t ∧
    c*p.size t*‖p.gradient ω‖ < p.gradient ω (point y-point b)

theorem cone.dist_lower (he : p.cone c t ω b y) : p.size t ≤ 2 * dist y b :=
  he.1.trans (point_le ..)

theorem cone.dist_upper (he : p.cone c t ω b y) : dist y b ≤ 2*p.size t :=
  (site_le ..).trans he.2.1.le

theorem cone.direction (hp : p.Valid) :
    p.cone c t ω b y ↔ p.size t ≤ ‖point y-point b‖ ∧ ‖point y-point b‖ < 2*p.size t ∧
      c*p.size t < @inner ℝ Space _ (Normal.direction (p.gradient ω)).val (point y-point b) := by
  rw [Normal.direction_inner (hp.gradient_pos _),lt_div_iff₀ (hp.gradient_pos _)]
  rfl

theorem cone.measurable (p : Layer) (c : ℝ) (t : ℕ) (b y : Site) :
    MeasurableSet {ω | p.cone c t ω b y} := by
  have : OpensMeasurableSpace Coeff := inferInstance
  have : SecondCountableTopology Coeff := inferInstance
  have : OpensMeasurableSpace Table := Pi.opensMeasurableSpace
  by_cases h : p.size t ≤ ‖point y-point b‖ ∧ ‖point y-point b‖ < 2*p.size t
  · simp only [cone,h.1,h.2,true_and]
    exact measurableSet_lt ((p.continuous_gradient.norm.measurable).const_mul _)
      ((p.continuous_gradient.clm_apply continuous_const).measurable)
  simp [cone,← and_assoc,h]

theorem cone.margin (he : p.cone c t ω b y) (hc : c ≤ 1)
    (hz : 16*dist z y ≤ c*p.size t) :
    p.size t ≤ 4*dist z b ∧ dist z b ≤ 3*p.size t ∧
    ‖point z-point b‖ ≤ 3*p.size t ∧
    c/2*p.size t*‖p.gradient ω‖ < p.gradient ω (point z-point b) := by
  have hv := mul_le_mul_of_nonneg_right hc (p.size_pos t).le
  have hn := he.dist_lower
  have hu := he.dist_upper
  have ht := point_le z y
  have hm : ‖point z-point b‖ ≤ 3*p.size t := by
    linarith only [norm_sub_le_norm_sub_add_norm_sub (point z) (point y) (point b),
      he.2.1,ht,hz,hv,p.size_pos t]
  refine ⟨by linarith only [dist_triangle_left y b z,dist_comm z y,hn,hz,hv,p.size_pos t],
    (site_le ..).trans hm,hm,?_⟩
  have hs := (p.gradient ω).le_opNorm (point y-point z)
  rw [Real.norm_eq_abs,norm_sub_rev,map_sub] at hs
  have hg := norm_nonneg (p.gradient ω)
  have hl : ‖point z-point y‖ ≤ c/2*p.size t := by linarith only [ht,hz,dist_nonneg (x := z) (y := y)]
  have hd := he.2.2
  rw [map_sub] at hd ⊢
  linarith only [hd,(abs_le.mp hs).2,mul_le_mul_of_nonneg_left hl hg]

theorem cone.inside (he : p.cone c t ω b y) (hc : c ≤ 1)
    (hz : 16*dist z y ≤ c*p.size t) (hb : p.near j b) :
    Inside p.origin (8*p.size 0) (point z) := by
  have hu := (he.margin hc hz).2.1
  exact (Inside.trans hb (site_inside.mpr hu)).mono (by
    linarith only [p.size_le j,p.size_le t,p.size_pos 0])

theorem cone.in_frame (he : p.cone c t ω b y) (hc : c ≤ 1)
    (hz : 16*dist z y ≤ c*p.size t) (hb : p.near j b) :
    z ∈ Relative.Probe.frame p.anchor p.s.v := by
  apply Relative.Probe.frame_inside
  have hu := (he.margin hc hz).2.1
  refine Local.inside_region (((inside_cell p.s.v p.anchor).symm.trans
    (Inside.trans hb (site_inside.mpr hu))).mono ?_)
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_two,← size_zero]
  linarith only [p.size_le j,p.size_le t,p.size_pos 0]

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long
end
