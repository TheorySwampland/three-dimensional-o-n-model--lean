module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trial.Setup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trial.Choice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pay the two marks with the same primitive and the same visit for every positive real perturbation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Source.Expansion (affine vary)
open Source.Lattice (Window)
open Source.Insertion (cov drift driveTest coefficient)

variable {F : Frame} {w : Window} {f g k ω b W : Point 2 → ℝ} {x : Point 2}
    {J : Site → ℝ} {i : Fin 3} {a t u v : ℝ}

open Source.Expansion (Series)
open Interpolate (Controlled Increment)
variable {C D p K L ε : ℝ}

open Equator.Quiet.Profile.Insertion (PositiveSource)
open Source.Expansion (Schedule Line)

namespace Trial

variable {B H M b l q r X p' : ℝ} {S : Schedule F.ν B} {z : Site}

open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Equator.Quiet.Profile.Insertion.Frame.Shell (δ)

variable {G : Primitive.Control} {Y : Shell F.ν B G} {R : ℝ}


theorem coupled (h : Packet F Y w M a q p C l) (hz : w.a ≤ ‖F.position z‖)
    (hf : PositiveSource f B) :
    F.Pairing f z (Y.T.margin * hole F Y z) (Y.T.margin * hole F Y z) Y.D := by
  obtain ⟨L,hw,_⟩ := h.common
  have hv := (stage h hz).2.1
  have hu := le_trans hv.1 hv.2
  have hb : l ≤ Y.T.margin*hole F Y z := hu.trans
    (le_mul_of_one_le_left (hw.ready.positive.le.trans hu)
      (by linarith only [Y.T.margin_ge]))
  refine Frame.pairing Y.P.free hw.ready.smooth hf.toCompactSource hf.nonneg Y.separate
    (hw.large.trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le))
    (hw.ready.large.trans (mul_le_mul_of_nonneg_right
      ((hw.ready.radius.trans hw.ready.room).trans hb) (exp_pos _).le)) ?_
  · exact (mul_le_of_le_one_left hw.ready.positive.le (by unfold δ; norm_num)).trans hb
  rw [hole,← mul_assoc Y.T.margin,Y.ratio,← mul_assoc]
  exact (mul_le_of_le_one_left (le_min zero_le_one (norm_nonneg _))
    (by unfold δ; norm_num)).trans (min_le_right ..)

structure Length (F : Frame) (w : Window) (ω : Point 2 → ℝ) (M p R : ℝ) : Prop where
  bounds : ∀ j, ‖F.position j‖ ≤ 4*w.L → ‖F.position j‖ ≤ R →
    |ω (F.position j)| ≤ M/2 ∧ exp (2*p*|ω (F.position j)|) ≤ R^12

theorem unit (h : Packet F Y w M a q p C l)
    (hs : Length F w ω M p R) (hz : Trim.useAt F w i R⁻¹ R z) :
    ∀ j ∈ ({0,z} : Finset Site), |F.correction 1 j ω/a| ≤ C*R^12 := by

  obtain ⟨L,hw,_⟩ := h.common
  have ha := pos_of_mul_pos_right
    (hw.ready.positive.trans_le (h.aperture.trans (h.inner.trans h.outer))) Y.fraction.1.le
  have hl := zero_lt_one.trans_le (h.test.trans h.edge)
  have hv := (Trim.space hz ha hl).2.le
  intro j hj
  have hj' : ‖F.position j‖ ≤ ‖F.position z‖ := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl
    · rw [Frame.position_zero,norm_zero]
      exact norm_nonneg _
    exact le_rfl
  obtain ⟨h₁,h₂⟩ := hs.bounds j (hj'.trans hv) (hj'.trans hz.2.2)
  rw [abs_div,abs_of_pos h.slice.size,div_le_iff₀ h.slice.size]
  have hb := zero_lt_one.trans_le h.budget
  have hp := h.slice.size
  exact (hw.count _ h₁).trans ((mul_le_mul_of_nonneg_left h₂
    (mul_nonneg hb.le hp.le)).trans_eq (by ring))

theorem run (h : Packet F Y w M a q p C l) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hf : SourceData f g B H) (hs : Length F w ω M p R)
    (hz : Trim.useAt F w i R⁻¹ R z)
    (he : Envelope F (schedule Y hB hH (C*R^12) (F.mass f)) f g K) :
    Run F (schedule Y hB hH (C*R^12) (F.mass f)) a l q (G.c*M) (hole F Y z)
      w.u w.v z f g ω K := by
  obtain ⟨L,hw,_⟩ := h.common
  have ha := pos_of_mul_pos_right
    (hw.ready.positive.trans_le (h.aperture.trans (h.inner.trans h.outer))) Y.fraction.1.le
  have hl := zero_lt_one.trans_le (h.test.trans h.edge)
  have hv := (Trim.space hz ha hl).1.le
  obtain ⟨hu,hv',hb,hsmall,hd⟩ := stage h hv
  have hσ : Y.σ ≤ 1/8 := by linarith only [Y.reserve,Y.small.2]
  have hp : ∀ t ∈ Icc (0:ℝ) (1/2), t/2 ∈ Icc (0:ℝ) 1 :=
    fun t ht => ⟨div_nonneg ht.1 zero_le_two,by linarith only [ht.2]⟩
  have h₀ (t : ℝ) : affine f 0 t = f := by simp [affine]
  have hr := regular hf hH (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩) hσ hb
  rw [affine,zero_smul,add_zero] at hr
  refine ⟨⟨?_,h.slice,hw.ready,hw.slow,h.smooth,hu,hv',hsmall,hd,unit h hs hz,?_,?_⟩,he,
    fun t ht => hf.uniform _ (hp t ht),
    fun t ht => coupled h hv (hf.uniform _ (hp t ht)),
    fun t ht j _ => regular hf hH (hp t ht) hσ hb j⟩
  · have hf₀ := source_zero hf
    exact ⟨Y.P.free,hw.ready.smooth,hf₀.toCompactSource,
      ⟨MeasureTheory.integrable_zero _ _ _,HasCompactSupport.zero⟩,
      fun t _ => by rw [h₀]; exact hf₀,fun t _ => by rw [h₀]; exact le_rfl⟩
  · intro t _
    rw [h₀]
    exact coupled h hv (source_zero hf)
  intro t _ j _
  rw [h₀]
  exact hr j

end Trial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
