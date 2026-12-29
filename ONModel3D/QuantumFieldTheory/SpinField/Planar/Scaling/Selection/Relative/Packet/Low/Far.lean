module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Answer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Flip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Limit
import Mathlib.Tactic.Linarith

/-! The insertion of a low invariant primary at a far point reads
every bounded region through the response at the origin. The leading
coefficient is independent of the direction of the far point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low

open Critical MeasureTheory Filter Stress
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open QFTInfra.Foundation (Point Config radius)
open Letter.Packet.Field Letter.Packet.Field.Plane.Vertex
open Letter.Packet.Field.Plane (chamber remote)
open Stress.Insertion.Radial (Eigen Lowest UnitRadius flow flow_symm)
open Annulus.Symmetry.Physical.Translation (shift)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net.Window (raw)
open Current.Lattice.Unique (Within)
open Recovery.Layer.Match.Sphere (rev)
open scoped Topology RealInnerProductSpace
open Annulus.Symmetry (fixedEigen mem_eigen)

variable {Q : FieldLaw 2} {Δ d : ℝ} (s : Radial.System Q Δ) (h : Joint Q)
    (ho : Critical.Interaction.OrthogonalLaw (normalizedLaw Q))
    {z : space Q Δ} {r R : Spacing} {w : ℕ → Point 2} {u : Point 2} {a : Block}
local notation "G" => magneticExtension (normalizedKernel Q)

theorem angular_low (hd₀ : d ≤ 3) (hz : z ∈ fixedEigen s ho d) (hl : Lowest z)
    (hd : Tendsto (fun n => radius (w n)) atTop atTop)
    (hu : Tendsto (fun n => (radius (w n))⁻¹ • w n) atTop (𝓝 u))
    (hn : radius u = 1) (hs : ∀ n, 4*r.val+2 < radius (w n))
    (ha : Within (chamber 0 r) a) (hg : a.good) :
    Tendsto (fun n => radius (w n)^(2*d) *
      ⟪insertion s h z (w n) unit,raw s.regular.products a⟫) atTop
      (𝓝 (answer s h d z r (raw s.regular.products a))) := by
  have he := mem_eigen.mp hz.1
  have ht := ((answer s h d z (double r)).continuous.tendsto _).comp
    (word_limit s hd hu hn hs ha)
  have hr : r.val ≤ (double r).val := le_mul_of_one_le_left r.property.le one_le_two
  have hb : chamber 0 r ⊆ chamber 0 (double r) := fun _ hy => lt_of_lt_of_le hy hr
  have hx : raw s.regular.products a ∈ Radial.interior Q 0 r := by
    rw [Radial.interior,Current.Lattice.Unique.regionSpace_ball s.regular.products
      s.regular s.moments]
    exact Current.Lattice.Unique.raw_mem _ ha
  rw [answer_congr s h (response_twist s h _ (flip s ho hd₀ hz hl hn) (ha.mono hb) hg),
    answer_grow s h he hr hx] at ht
  exact ht.congr fun n => (answer_zoom s h he hl (away (large (hs n)))
    (ha.mono (separate (large (hs n)))) (zoom_inside s (large (hs n)) ha)).symm

theorem distant_low (hd₀ : d ≤ 3) (hz : z ∈ fixedEigen s ho d) (hl : Lowest z)
    {F : Radial.Ambient Q} (hF : F ∈ Radial.interior Q 0 r) :
    Tendsto (fun x : Point 2 => radius x^(2*d) * ⟪insertion s h z x unit,F⟫)
      (comap radius atTop) (𝓝 (answer s h d z r F)) := by
  apply distant
  intro y hd u hn hu
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hd.eventually (eventually_gt_atTop (4*r.val+2)))
  apply (tendsto_add_atTop_iff_nat N).mp
  let w := fun n => y (n+N)
  have hs (n : ℕ) : 4*r.val+2 < radius (w n) := hN _ (Nat.le_add_left N n)
  let U (n : ℕ) := radius (w n)^(2*d) • innerSL ℝ (insertion s h z (w n) unit)
  have hc : 0 ≤ (2*r.val)^d*‖z‖ :=
    mul_nonneg (Real.rpow_nonneg (mul_nonneg zero_le_two r.property.le) _) (norm_nonneg _)
  refine extend (U := U) (V := answer s h d z r)
    (Stress.Shear.Net.Window.placed_total s.regular s.moments Δ 0 r) hc ?_ ?_ hF
  · intro n X hX
    rw [Real.norm_eq_abs]
    exact answer_uniform s h (mem_eigen.mp hz.1) hl (large (hs n)) hX
  intro b
  exact angular_low s h ho hd₀ hz hl (hd.comp (tendsto_add_atTop_nat N))
    (hu.comp (tendsto_add_atTop_nat N)) hn hs (placed_in Δ r b).1 (placed_in Δ r b).2

theorem far_cost (h₀ : 0 ≤ d) (hd : d ≤ 3) (hz : Eigen G Δ d z) (hl : Lowest z)
    {F : Radial.Ambient Q} (hF : F ∈ Radial.interior Q 0 r) (x : Point 2) :
    |radius x ^ (2*d) * ⟪insertion s h z x unit,F⟫| ≤
      (2*r.val+2)^6 * ‖z‖ * ‖F‖ := by
  have hr : 0 < r.val := r.property
  have hx : 0 ≤ radius x := Real.sqrt_nonneg _
  have hb : 1 ≤ 2*r.val+2 := by linarith only [hr]
  have hp {t : ℝ} (ht : t ≤ 6) : (2*r.val+2)^t ≤ (2*r.val+2)^6 := by
    refine (Real.rpow_le_rpow_of_exponent_le hb (show t ≤ ((6:ℕ):ℝ) by exact_mod_cast ht)).trans_eq ?_
    exact Real.rpow_natCast _ _
  rcases le_or_gt (radius x) (2*r.val+2) with ht|ht
  · rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg hx _),mul_assoc]
    have hh := abs_real_inner_le_norm (insertion s h z x unit) F
    rw [insertion_norm,show unit.val = 1 from rfl,one_pow,inv_one,one_mul] at hh
    refine mul_le_mul ?_ hh (abs_nonneg _) (by positivity)
    exact (Real.rpow_le_rpow hx ht (by linarith only [h₀])).trans (hp (by linarith only [hd]))
  refine (answer_uniform s h hz hl ht hF).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (norm_nonneg _)
  refine (Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_right zero_le_two) h₀).trans ?_
  exact hp (by linarith only [hd])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low
end
