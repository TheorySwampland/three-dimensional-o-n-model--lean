module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Space
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Dense
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The double cones and their distant complements satisfy the geometric
hypotheses of the local current, and the dilation of the net rescales them. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial

open Filter Set UniqueCFT.Geometry.Wedge UniqueCFT.Modular
open UniqueCFT.Geometry.Pulse (position plane shadow develop position_plane time_plane)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_open)
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {T : Translation E} {W : ℝ → Motion E} (S : Axis.Dilation.Space G T W)
include S

variable {net : Set ℂ → VonNeumannAlgebra E} (hnet : ∀ D, IsOpen D → planeNet G.net D = net D)
include hnet

omit S in
private theorem plane_mem {D : Set ℂ} (hD : IsOpen D) {X : E →L[ℂ] E}
    (hX : X ∈ G.net.alg (develop D)) : X ∈ net D := by
  rwa [← hnet D hD,planeNet_open G.net hD]

/-- The double cones and a distant half space, seen in coordinate half planes. -/
theorem space_regions : Regions (travel T) (sided net) G.vacuum (fun r => G.net.alg (near r))
    (fun r => G.net.alg (far r)) where
  mono h hrs := G.net.mono fun q hq => lt_of_lt_of_le hq hrs
  apart r hr := by
    refine G.locality (far r) (near r) (open_far r) (open_near r) fun p hp q hq => ?_
    rw [UniqueCFT.Geometry.Pulse.spacelike_dist,dist_eq_norm]
    have h₁ : 7*r < (position p).re - |UniqueCFT.Geometry.Pulse.time p| := hp
    have h₂ : |UniqueCFT.Geometry.Pulse.time q| + ‖position q‖ < r := hq
    have h₃ := abs_sub (UniqueCFT.Geometry.Pulse.time p) (UniqueCFT.Geometry.Pulse.time q)
    have h₄ := norm_sub_norm_le (position p) (position q)
    have h₅ := (le_abs_self _).trans (Complex.abs_re_le_norm (position p))
    linarith
  inner r hr p u hu h₁ h₂ X hX := by
    have hu₀ : 0 < u := hr.trans_le hu
    have hpos : ∃ i : Fin 4, 14/5*u ≤ ![-p.2.re,p.2.re,-p.2.im,p.2.im] i := by
      by_contra hn
      push Not at hn
      have e₀ : -p.2.re < 14/5*u := hn 0
      have e₁ : p.2.re < 14/5*u := hn 1
      have e₂ : -p.2.im < 14/5*u := hn 2
      have e₃ : p.2.im < 14/5*u := hn 3
      have hs : ‖p.2‖^2 = p.2.re^2 + p.2.im^2 := by
        rw [Complex.sq_norm,Complex.normSq_apply]
        ring
      nlinarith [norm_nonneg p.2]
    obtain ⟨i,hi⟩ := hpos
    refine ⟨side i u,side_open i u,fun y hy => side_norm hy,?_⟩
    rw [sided_eq net i hu₀]
    refine plane_mem hnet (side_open i u) (space_move S (-p) (fun q hq => ?_) hX)
    have h₃ : |UniqueCFT.Geometry.Pulse.time q| + ‖position q‖ < r := hq
    refine develop_norm fun z hz => ?_
    rw [position_place,time_place,Prod.fst_neg] at hz
    have h₄ := abs_add_le (UniqueCFT.Geometry.Pulse.time q) (-p.1)
    rw [abs_neg] at h₄
    have h₅ : ‖z + p.2‖ < 5/4*u := by
      have he : z + p.2 = z - (position q + (-p).2) + position q := by
        rw [Prod.snd_neg]
        ring
      rw [he]
      have := norm_add_le (z - (position q + (-p).2)) (position q)
      linarith
    have h₆ := (Complex.abs_re_le_norm (z + p.2)).trans_lt h₅
    have h₇ := (Complex.abs_im_le_norm (z + p.2)).trans_lt h₅
    rw [Complex.add_re,abs_lt] at h₆
    rw [Complex.add_im,abs_lt] at h₇
    fin_cases i
    · change 14/5*u ≤ -p.2.re at hi
      change u < z.re
      linarith [h₆.1]
    · change 14/5*u ≤ p.2.re at hi
      change u < -z.re
      linarith [h₆.2]
    · change 14/5*u ≤ -p.2.im at hi
      change u < z.im
      linarith [h₇.1]
    · change 14/5*u ≤ p.2.im at hi
      change u < -z.im
      linarith [h₇.2]
  outer r hr p h₁ h₂ X hX := by
    refine ⟨side 0 r,side_open 0 r,fun y hy => side_norm hy,?_⟩
    rw [sided_eq net 0 hr]
    refine plane_mem hnet (side_open 0 r) (space_move S (-p) (fun q hq => ?_) hX)
    have h₃ : 7*r < (position q).re - |UniqueCFT.Geometry.Pulse.time q| := hq
    refine develop_norm fun z hz => ?_
    rw [position_place,time_place,Prod.fst_neg] at hz
    have h₄ := abs_add_le (UniqueCFT.Geometry.Pulse.time q) (-p.1)
    rw [abs_neg] at h₄
    have h₅ := (neg_le_abs _).trans ((Complex.abs_re_le_norm (z - (position q + (-p).2))).trans hz)
    have h₆ := (le_abs_self _).trans (Complex.abs_re_le_norm p.2)
    simp only [Complex.sub_re,Complex.add_re,Prod.snd_neg,Complex.neg_re] at h₅
    change r < z.re
    linarith
  dense := by
    have hR := travel_shift T
    have hU : Group (time (travel T)) := ⟨hR.zero,fun s t => by
      have h := hR.add (s,0) (t,0)
      rwa [Prod.mk_add_mk,add_zero] at h⟩
    have hs : Strong (time (travel T)) := fun v => (hR.strong v).comp (continuous_id.prodMk continuous_const)
    have hn : (near (1/2)).Nonempty := ⟨plane 0,by
      change |UniqueCFT.Geometry.Pulse.time _| + ‖position _‖ < 1/2
      rw [position_plane,time_plane,abs_zero,norm_zero]
      norm_num⟩
    refine (smooth_dense hU hs (G.cyclic _ (open_near (1/2)) hn) (N := G.net.alg (near 1)) ?_).mono ?_
    · filter_upwards [Metric.ball_mem_nhds (0:ℝ) (half_pos one_pos)] with t ht X hX
      rw [Metric.mem_ball,Real.dist_eq,sub_zero] at ht
      have hX' := mem_conjugate.mp hX
      have h := space_move S (t,0) (O := near (1/2)) (O' := near 1) (fun q hq => ?_) hX'
      · rwa [show (travel T (t,0)).conjStarAlgEquiv _ = X from
          (time (travel T) t).conjStarAlgEquiv.apply_symm_apply X] at h
      · have h₁ : |UniqueCFT.Geometry.Pulse.time q| + ‖position q‖ < 1/2 := hq
        change |UniqueCFT.Geometry.Pulse.time _| + ‖position _‖ < 1
        rw [time_place,position_place,add_zero]
        have := abs_add_le (UniqueCFT.Geometry.Pulse.time q) t
        linarith
    · rintro _ ⟨X,hX,rfl⟩
      exact ⟨1,one_pos,X,hX,rfl⟩
  outer_dense r hr := by
    have hR := travel_shift T
    have hU : Group (time (travel T)) := ⟨hR.zero,fun s t => by
      have h := hR.add (s,0) (t,0)
      rwa [Prod.mk_add_mk,add_zero] at h⟩
    have hs : Strong (time (travel T)) := fun v => (hR.strong v).comp (continuous_id.prodMk continuous_const)
    have hn : (far (2*r)).Nonempty := ⟨plane ((15*r : ℝ) : ℂ),by
      change 7*(2*r) < (position _).re - |UniqueCFT.Geometry.Pulse.time _|
      rw [position_plane,time_plane,abs_zero,Complex.ofReal_re]
      linarith⟩
    refine smooth_dense hU hs (G.cyclic _ (open_far (2*r)) hn) ?_
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hr] with t ht X hX
    rw [Metric.mem_ball,Real.dist_eq,sub_zero] at ht
    have hX' := mem_conjugate.mp hX
    have h := space_move S (t,0) (O := far (2*r)) (O' := far r) (fun q hq => ?_) hX'
    · rwa [show (travel T (t,0)).conjStarAlgEquiv _ = X from
        (time (travel T) t).conjStarAlgEquiv.apply_symm_apply X] at h
    · have h₁ : 7*(2*r) < (position q).re - |UniqueCFT.Geometry.Pulse.time q| := hq
      change 7*r < (position _).re - |UniqueCFT.Geometry.Pulse.time _|
      rw [time_place,position_place,add_zero]
      have := abs_add_le (UniqueCFT.Geometry.Pulse.time q) t
      linarith

/-- Bounded plane regions and double cones contain each other. -/
theorem space_nested : Nested (travel T) net (fun r => G.net.alg (near r)) where
  absorb C ho hb := by
    obtain ⟨ρ,hρ,hC⟩ := hb.subset_ball_lt 0 0
    refine ⟨ρ + 1,by positivity,?_⟩
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) one_pos] with t ht X hX
    rw [Metric.mem_ball,Real.dist_eq,sub_zero] at ht
    rw [← hnet C ho,planeNet_open G.net ho] at hX
    refine space_move S (t,0) (fun q hq => ?_) hX
    have h₁ : |UniqueCFT.Geometry.Pulse.time q| + ‖position q‖ < ρ := by
      have hz (z : ℂ) (h : ‖z - position q‖ ≤ |UniqueCFT.Geometry.Pulse.time q|) : ‖z‖ < ρ := by
        have := hC (hq (show z ∈ shadow q by
          change z ∈ Metric.closedBall _ _
          rwa [Metric.mem_closedBall,dist_eq_norm]))
        rwa [mem_ball_zero_iff] at this
      by_cases h₀ : position q = 0
      · have h := hz (|UniqueCFT.Geometry.Pulse.time q| : ℝ) (by
          rw [h₀,sub_zero,Complex.norm_real,Real.norm_of_nonneg (abs_nonneg _)])
        rw [Complex.norm_real,Real.norm_of_nonneg (abs_nonneg _)] at h
        rwa [h₀,norm_zero,add_zero]
      · have hn := norm_pos_iff.mpr h₀
        have h := hz (position q + ((|UniqueCFT.Geometry.Pulse.time q| / ‖position q‖ : ℝ) : ℂ) * position q) (by
          rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
            div_mul_cancel₀ _ hn.ne'])
        have he : position q + ((|UniqueCFT.Geometry.Pulse.time q| / ‖position q‖ : ℝ) : ℂ) * position q =
            ((1 + |UniqueCFT.Geometry.Pulse.time q| / ‖position q‖ : ℝ) : ℂ) * position q := by
          push_cast
          ring
        rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),add_mul,one_mul,
          div_mul_cancel₀ _ hn.ne'] at h
        linarith
    change |UniqueCFT.Geometry.Pulse.time _| + ‖position _‖ < ρ + 1
    rw [time_place,position_place,add_zero]
    have := abs_add_le (UniqueCFT.Geometry.Pulse.time q) t
    linarith
  plane r _ := by
    refine ⟨Metric.ball 0 r,Metric.isOpen_ball,Metric.isBounded_ball,fun X hX => ?_⟩
    refine plane_mem hnet Metric.isOpen_ball (G.net.mono (fun q hq => develop_norm fun z hz => ?_) hX)
    have h₁ : |UniqueCFT.Geometry.Pulse.time q| + ‖position q‖ < r := hq
    rw [mem_ball_zero_iff]
    have h₂ := norm_add_le (z - position q) (position q)
    rw [sub_add_cancel] at h₂
    linarith

omit S hnet in
/-- The dilation of the net rescales the current of a germ of dimension three. -/
theorem space_dilation {V : ℝ → Motion E} (hV : Axis.Dilation.Dilates G T V) {κ : ℝ → E →L[ℂ] E}
    (g : Germ (travel T) κ (Fin 3)) (s : ℝ)
    (hg : ∀ k a, 0 < a → ∀ v, V s (g.op k a a v) =
      Real.exp s^3 • g.op k (Real.exp s * a) (Real.exp s * a) (V s v)) :
    Dilation g (fun r => G.net.alg (near r)) G.vacuum (V s) (Real.exp s) where
  positive := Real.exp_pos s
  vacuum := hV.vacuum s
  shift p v := by
    have h : Real.exp s • place p = place (Real.exp s • p) := by
      have h₁ : plane (Real.exp s • p.2) = Real.exp s • plane p.2 := by
        simp only [plane,Complex.real_smul,Complex.re_ofReal_mul,Complex.im_ofReal_mul,Prod.smul_mk,
          smul_eq_mul]
      rw [place,place,smul_add,Prod.smul_fst,Prod.smul_snd,h₁,smul_smul,smul_eq_mul]
    change V s (T.op (place p) v) = T.op (place (Real.exp s • p)) (V s v)
    rw [hV.translate,h]
  region r hr X hX := by
    have h₁ : (V s).conjStarAlgEquiv X ∈ conjugate (V s) (G.net.alg (near r)) := by
      refine mem_conjugate.mpr ?_
      rwa [StarAlgEquiv.symm_apply_apply]
    rw [hV.image s _ (open_near r)] at h₁
    refine G.net.mono ?_ h₁
    rintro _ ⟨q,hq,rfl⟩
    have h₂ : |UniqueCFT.Geometry.Pulse.time q| + ‖position q‖ < r := hq
    change |UniqueCFT.Geometry.Pulse.time (Real.exp s • q)| + ‖position (Real.exp s • q)‖ < Real.exp s * r
    have h₃ : UniqueCFT.Geometry.Pulse.time (Real.exp s • q) = Real.exp s * UniqueCFT.Geometry.Pulse.time q := by
      simp only [UniqueCFT.Geometry.Pulse.time,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      ring
    have h₄ : position (Real.exp s • q) = Real.exp s • position q := by
      apply Complex.ext
      · change (Real.exp s • q).2.1 = (Real.exp s • position q).re
        rw [Complex.real_smul,Complex.re_ofReal_mul]
        rfl
      · simp only [position,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Complex.real_smul,Complex.im_ofReal_mul]
        ring
    rw [h₃,h₄,abs_mul,norm_smul,Real.norm_of_nonneg (Real.exp_pos s).le,abs_of_pos (Real.exp_pos s),← mul_add]
    exact mul_lt_mul_of_pos_left h₂ (Real.exp_pos s)
  germ := hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial
