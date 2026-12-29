module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile

/-! An interior prediction through a small box is controlled by a radial
heat norm. First test against a row in a separating shell. A single dilation
turns that pairing into a reflection at radius one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Dual

open Critical Critical.Interaction MeasureTheory Filter
open QFTInfra.Foundation (Point)
open NonGaussian (betaChi)
open Thermal.Bond (Magnetic)
open Thermal.Bond.Single
open Planar.Recovery.Strong.Magnetic (info info_le info_mono)
open Planar.Recovery.Layer.Match.Sphere (Row)
open scoped InnerProductSpace Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ b r : ℝ}

open Planar.Recovery
open Planar.Recovery.Strong.Exterior (Cylinder)
open Thermal.Bond (probe Vector read)
open scoped BoundedContinuousFunction

variable {D U : Set (Point 2)} {Y : Thermal.Bond.Test}

open Planar.Recovery.Layer.Match.Sphere (scale_support rev Positive)
open Stress.Multiple.Expansion.Window (width kelvin_acts)
open Stress.Geometry (radius_smul interaction_radius)
open Planar.Recovery.Separation (Conditional of_closed)

variable {R T : Row} {s : Spacing}

def remote (Δ : ℝ) (R : Row) := (R.invert Δ).shrink Δ quarter

def layer (s : Spacing) := {x : Point 2 | s.val/8 < radius x ∧ radius x < s.val/4}

def cube (s : Spacing) := Metric.ball (0 : Point 2) (s.val/8/2)

theorem separates (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (h : Realizes ν S f u Q) (hs : s.val ≤ 1) : Conditional Q (cube s) exterior (layer s) := by
  let A := {x : Point 2 | radius x ≤ s.val/8}
  let B := {x : Point 2 | s.val/4 ≤ radius x}
  have hpos : 0 < s.val := s.property
  have hd : Disjoint A B := Set.disjoint_left.mpr fun _ ha hb =>
    (by linarith only [hpos] : s.val/8 < s.val/4).not_ge (hb.trans ha)
  have he : (layer s)ᶜ = A ∪ B := by
    ext x
    simp only [layer,A,B,Set.mem_compl_iff,Set.mem_union,Set.mem_ofPred_eq,not_and_or,not_lt]
  refine of_closed hν hS (vanishing_reciprocal h.strict h.pos) h.limit.1
    (cluster_competes hν hS hf h.cluster).1 (isClosed_le Collision.radius_continuous continuous_const)
    (isClosed_le continuous_const Collision.radius_continuous) hd he ?_ ?_
  · intro x hx
    rw [cube,Metric.mem_ball,dist_zero_right] at hx
    exact (Collision.Ring.radius_le_two_norm x).trans (by linarith only [hx])
  intro x hx
  exact le_trans (div_le_div_of_nonneg_right hs (by norm_num)) (le_of_lt hx)

theorem remote_out (h : R.inside) (Δ : ℝ) : Supported exterior (remote Δ R) := by
  refine ⟨((h.good.invert Δ).shrink Δ quarter).compact,fun i x hx => ?_⟩
  obtain ⟨y,hy,rfl⟩ := scale_support Δ quarter ((h.good.invert Δ).compact i) hx
  obtain ⟨z,hz,rfl⟩ := (kelvin_acts Δ).support (h.good i) hy
  change 1/4 < radius (quarter.val • UniqueCFT.Kelvin.inv z)
  rw [interaction_radius,radius_smul quarter.property.le,← interaction_radius,
    show radius (UniqueCFT.Kelvin.inv z) = (radius z)⁻¹ from
      UniqueCFT.Kelvin.radius_inv ((h.good i).nonzero hz)]
  exact lt_mul_of_one_lt_right quarter.property
    ((one_lt_inv₀ (Collision.radius_pos ((h.good i).nonzero hz))).mpr ((h i).2 z hz))

theorem scale_in (h : Supported (layer s) T) (hs : s.val ≤ 1) (Δ : ℝ) :
    (T.shrink Δ (width (rev s) four)).inside := by
  have hi : Supported interior T := by
    refine ⟨h.1,fun i x hx => ?_⟩
    obtain ⟨hl,hr⟩ := h.2 i hx
    exact ⟨lt_trans (div_pos s.property (by norm_num)) hl,hr.trans_le
      (div_le_div_of_nonneg_right hs (by norm_num))⟩
  intro i
  refine ⟨(interior_good hi).shrink Δ _ i,fun x hx => ?_⟩
  obtain ⟨y,hy,rfl⟩ := scale_support Δ _ (h.1 i) hx
  rw [interaction_radius,radius_smul (width (rev s) four).property.le,← interaction_radius]
  change s.val⁻¹ * 4 * radius y < 1
  rw [mul_assoc,inv_mul_lt_iff₀ s.property]
  linarith only [(h.2 i hy).2]

def size (Q : FieldLaw 2) (Δ : ℝ) (s : Spacing) (R : Row) :=
  Row.pair Q (R.shrink Δ s) ((R.shrink Δ s).invert Δ)

theorem reflects (hp : Positive Q Δ) (hc : Stress.ConformalLaw Q Δ)
    (hs : s.val ≤ 1) (hr : R.inside) (ht : Supported (layer s) T)
    (hx : R.square Q) (hy : T.square Q) :
    Row.pair Q T (remote Δ R) ^ 2 ≤ Row.pair Q T T * size Q Δ s R := by
  let b := width (rev s) four
  have hi := scale_in ht hs Δ
  have hj := hr.shrink Δ hs
  have hy' : (T.shrink Δ b).square Q := hy.move hc ht.1 b 0
  have hx' : (R.shrink Δ s).square Q := hx.move hc hr.good.compact s 0
  have he : (remote Δ R).shrink Δ b = (R.shrink Δ s).invert Δ := by
    rw [remote,Row.shrink_shrink,Row.shrink_invert hr.good]
    have hb : width b quarter = rev s := by
      apply Subtype.ext
      change s.val⁻¹ * 4 * (1/4) = s.val⁻¹
      ring
    rw [hb]
  have hm : Row.pair Q (T.shrink Δ b) ((T.shrink Δ b).invert Δ) ≤ Row.pair Q T T := by
    have hh := Row.pair_sq hy' (hy'.invert hc hi.good)
    rw [← Row.pair_invert hc hi.good hi.good,Row.shrink_pair hc ht.1] at hh
    exact le_of_sq_le_sq (hh.trans_eq (sq _).symm) (Row.pair_nonneg ..)
  rw [Row.pair_move hc ht.1 (remote_out hr Δ).1 b 0]
  change Row.pair Q (T.shrink Δ b) ((remote Δ R).shrink Δ b) ^ 2 ≤ _
  rw [he]
  exact (hp.cauchy hc hi hj hy' hx').trans
    (mul_le_mul_of_nonneg_right hm (hp.nonneg hc hj hx'))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Dual
end
