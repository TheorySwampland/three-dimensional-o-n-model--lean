module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Pulse

/-! An exterior magnetic word may be clipped on the lattice and on
the radial sphere with the same threshold and inverse normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving

open Filter
open scoped Topology InnerProductSpace

open Critical Critical.Interaction MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Stress (ConformalLaw magneticExtension)
open Stress.Shear
open Stress.Shear.Net (localSpace)
open Stress.Shear.Net.Window (Atom Interior placed reflected radial)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Positive (Magnetic)
open Stress.Insertion.Radial (BoundedOrbit flow)
open Planar.Recovery.Layer.Match.Sphere (unit)
open Planar.Recovery.Layer.Match.Sphere renaming Row → Reading
open Uniqueness.Rank.Radial.Wall (RealizesRow)

variable {μ : FieldLaw 2} {K : Kernel 2} {Δ : ℝ} {X Y : Reading}

open Stress.Fixed.Construction.Trim (clip clip_bound)
open Planar.Recovery.Layer.Match.Sphere.Row (invert_invert)
variable {a : Block} {T : ℝ}

structure Remote (a : Block) : Prop where
  compact : a.compact
  far : ∀ i, tsupport ⇑(a.f i) ⊆ outside

namespace Remote

variable (ha : Remote a)

def bounded (hT : 0 < T) : Cell outside where
  n := a.n
  color := a.l
  test := a.f
  inside i := ⟨ha.compact i,ha.far i⟩
  rule z := clip T (∏ i, z i) / T
  continuous := (continuous_const.min (continuous_const.max
    (continuous_finsetProd _ fun i _ => continuous_apply i))).div_const _
  bound z := by
    rw [abs_div,abs_of_pos hT]
    exact (div_le_one hT).mpr (Stress.Fixed.Construction.Trim.clip_bound hT.le _)

def cut (hT : 0 < T) : Test := Finsupp.single (ha.bounded hT) T

include ha in
theorem good : a.good := (ha.bounded one_pos).good

include ha in
theorem interior (Δ : ℝ) : Interior (a.invert Δ) := by
  refine ⟨ha.good.invert Δ,fun i y hy => ?_⟩
  rw [← Stress.Geometry.interaction_radius]
  exact ((ha.bounded one_pos).inverted Δ i).2 y hy

theorem cut_apply (hT : 0 < T) (Δ : ℝ) (ω : Field 2) :
    T * ((ha.bounded hT).row.invert Δ).apply ω =
      clip T ((word (a.invert Δ)).apply ω) :=
  (mul_comm T _).trans (div_mul_cancel₀ _ hT.ne')

theorem cut_observe {S : LatticeFamily} (hS : IsRawField S) (r z : Spacing) (hT : 0 < T) :
    observe hS r z (ha.cut hT) = clipped T (sample hS r z (word a)) := by
  rw [cut,observe_atom]
  ext σ
  exact (mul_comm T _).trans (div_mul_cancel₀ _ hT.ne')

theorem error (h : Chart μ K Δ) (hT : 0 < T) :
    ‖h.image (ha.cut hT) - radial K Δ (a.invert Δ)‖ ^ 2 ≤
      ∫ ω, (clip T ((word (a.invert Δ)).apply ω) - (word (a.invert Δ)).apply ω)^2 ∂μ.toMeasure := by
  let b : Atom := ⟨_,ha.interior Δ⟩
  let c := ha.bounded hT
  have hb : (word b.val).square μ := (placed_word h.regular.products Δ b).square
  have hc := square_of_bound μ (c.invert_bound Δ)
  let u := h.localRow (word_inside b.property) hb
  let v := h.localRow (c.inverted Δ) hc
  have hu : ⇑(u : Net.Space μ) =ᵐ[μ.toMeasure] (word b.val).apply := h.local_value _ _
  have hv : ⇑(v : Net.Space μ) =ᵐ[μ.toMeasure] (c.row.invert Δ).apply := h.local_value _ _
  have he : h.image (ha.cut hT) - radial K Δ b.val = h.contract (T • v - u) := by
    rw [cut,h.image_atom,← h.word_project b hb,map_sub,map_smul]
    rfl
  refine (pow_le_pow_left₀ (norm_nonneg _) ((congrArg norm he).le.trans (h.norm_contract _)) 2).trans_eq ?_
  change ‖T • (v : Net.Space μ) - (u : Net.Space μ)‖^2 = _
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu,hv,Lp.coeFn_sub (T • (v : Net.Space μ)) (u : Net.Space μ),
    Lp.coeFn_smul T (v : Net.Space μ)] with ω h₁ h₂ h₃ h₄
  rw [h₃,Pi.sub_apply,h₄,Pi.smul_apply,h₁,h₂,smul_eq_mul,ha.cut_apply hT,Real.inner_apply,sq]

theorem close (h : Chart μ K Δ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ hT : 0 < T, ‖h.image (ha.cut hT) - radial K Δ (a.invert Δ)‖ < ε := by
  let b : Atom := ⟨_,ha.interior Δ⟩
  have hb := (placed_word h.regular.products Δ b).square
  have ht := clip_sq (word b.val).continuous_apply hb
  exact (ht.eventually_lt_const (sq_pos_of_pos he)).mono fun _ hi hT =>
    lt_of_pow_lt_pow_left₀ 2 he.le ((ha.error h hT).trans_lt hi)

end Remote

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving
end
