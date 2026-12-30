module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Rim.Dual
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Tilt a one-parameter family of half-annuli by a small downward
translation. Their closures are strictly nested even on the straight
segments, so a regular cut can be chosen and then translated back. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Rim

open Set Metric Filter MeasureTheory Real
open Loop.Time
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.Sweep (PlanarMap PlanarRigid)
open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_commutant)
open UniqueCFT.Geometry.Pulse (above below)
open UniqueCFT.Modular.Inclusion (Ground)
open Strong.Opening (frameCharge)
open scoped ENNReal Topology Pointwise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {Ω : H}
    {τ : ℕ → ℝ} {V : Filter Light.Index} {U : Ultrafilter ℕ}
    {X Y N A B F : Set ℂ} {b c p z : ℂ} {s r t d R : ℝ}

open Complex (I)

structure Band (d r t : ℝ) : Prop where
  pos : 0 < d
  small : d < 1/1024
  inner : 2*d < t
  outer : t < 3*d
  left : 1/16 < r
  right : r < 1/8

theorem Band.radius (h : Band d r t) : 0 < r := by linarith only [h.left]
theorem Band.hole (h : Band d r t) : 0 < t := by linarith only [h.pos,h.inner]
theorem Band.gap (h : Band d r t) : 2*t < r := by linarith only [h.left,h.outer,h.small]

theorem region_open (c : ℂ) (r t : ℝ) : IsOpen (region c r t) :=
  (base_open c t).inter isOpen_ball

theorem Band.nonempty (h : Band d r t) (c : ℂ) : (region c r t).Nonempty := by
  have hi : dist ((2*t) • I + c) c = 2*t := by
    rw [dist_eq_norm,add_sub_cancel_right,norm_smul,Complex.norm_I,mul_one,
      Real.norm_of_nonneg (mul_nonneg two_pos.le h.hole.le)]
  refine ⟨(2*t) • I + c,⟨?_,fun hc => ?_⟩,mem_ball.mpr (hi.trans_lt h.gap)⟩
  · change c.im < ((2*t) • I + c).im
    rw [Complex.add_im,Complex.smul_im,Complex.I_im,smul_eq_mul,mul_one]
    linarith only [h.hole]
  linarith only [mem_closedBall.mp hc,hi,h.hole]

private def shift (d u : ℝ) := (-(d*u/8)) • I
private def large (u : ℝ) := 1/16+u/32
private def small (d u : ℝ) := 3*d-u*d/2
private def family (d u : ℝ) := region (shift d u) (large u) (small d u)

private theorem admissible (hd : 0 < d) (hs : d < 1/1024)
    {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) : Band d (large u) (small d u) := by
  refine ⟨hd,hs,?_,?_,?_,?_⟩ <;> dsimp only [large,small] <;>
    linarith only [hu.1,hu.2,hd,mul_pos hu.1 hd,mul_lt_mul_of_pos_right hu.2 hd]

private theorem strict (hd : 0 < d) (hs : d < 1/1024) {u v : ℝ} (h : u < v) :
    closure (family d u) ⊆ family d v := by
  have hl := mul_lt_mul_of_pos_left h hd
  have hdv : dist (shift d u) (shift d v) = d*(v-u)/8 := by
    rw [dist_eq_norm,shift,shift,← sub_smul,norm_smul,Complex.norm_I,mul_one,
      Real.norm_of_nonneg (by linarith only [hl])]
    ring
  have hc : (shift d v).im < (shift d u).im := by
    simp only [shift,Complex.smul_im,Complex.I_im,smul_eq_mul,mul_one]
    linarith only [hl]
  have ha : closure (family d u) ⊆ {z : ℂ | (shift d u).im ≤ z.im} :=
    closure_minimal (fun _ hz => (show _ < _ from hz.1.1).le)
      (isClosed_le continuous_const Complex.continuous_im)
  have hb : closure (family d u) ⊆ (ball (shift d u) (small d u))ᶜ :=
    closure_minimal (fun _ hz he => hz.1.2 (ball_subset_closedBall he)) isOpen_ball.isClosed_compl
  intro z hz
  have h₁ := le_of_not_gt (mt mem_ball.mpr (hb hz))
  have h₂ := mem_closedBall.mp (closure_ball_subset_closedBall (closure_mono
    (show family d u ⊆ ball (shift d u) (large u) from inter_subset_right) hz))
  refine ⟨⟨hc.trans_le (ha hz),fun he => ?_⟩,mem_ball.mpr ?_⟩
  · have h₃ := mem_closedBall.mp he
    change dist z (shift d v) ≤ small d v at h₃
    unfold small at h₁ h₃
    linarith only [h₁,h₃,hdv,hl,dist_triangle_right z (shift d u) (shift d v)]
  unfold large at h₂ ⊢
  linarith only [h₂,hdv,h,mul_lt_mul_of_pos_right hs (sub_pos.mpr h),
    dist_triangle z (shift d u) (shift d v)]

theorem select [TopologicalSpace.SeparableSpace H] (q : Lower.Source G τ V)
    (hg : Corner.Circles G) (hd : 0 < d) (hs : d < 1/1024) :
    ∃ r t : ℝ, Band d r t ∧
      frameCharge G.vacuum (planeNet G.net) (base 0 t) (ball 0 r) (probe 0 t) ≤
        frameCharge G.vacuum (planeNet G.net) (below 0) (ball 0 r) (probe 0 t) := by
  have he := Dual.countable_exception (D := family d) (I := Ioo (0:ℝ) 1) q
    (fun _ _ => isBounded_ball.subset inter_subset_right) (fun _ _ => region_open _ _ _)
    (fun u hu => (admissible hd hs hu).nonempty (shift d u)) (fun _ _ _ _ h => strict hd hs h)
  obtain ⟨u,hu,h⟩ := (he.dense_compl ℝ).exists_between zero_lt_one
  have h₀ := admissible hd hs h
  have ht : (planeNet G.net (closure (family d u))ᶜ).commutant = planeNet G.net (family d u) :=
    by_contra fun hn => hu ⟨h,hn⟩
  have hy := reverse q hg h₀.radius h₀.hole (by linarith only [h₀.gap,h₀.hole])
    (c := shift d u) ht
  obtain ⟨h₁,h₂⟩ := centered q.rigid q.unit (shift d u) (large u) (small d u)
  rw [h₁,h₂] at hy
  exact ⟨_,_,h₀,hy⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Rim
