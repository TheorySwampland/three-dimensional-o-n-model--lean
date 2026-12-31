module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Shell.Polar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Sum.Series
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The logarithmic interval used by the polar transfer is
contained in the same retained visit as the primitive. It
suffices to check the smallest annulus for all lattice margins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open NonGaussian Real Set Stress.Fixed
open Window.Ramp.Budget.Plan.Scale (State)
open QFTInfra.Foundation (Point)

open Critical Stress.Fixed.Construction.Mesh
open Rigid.Special.WallFilter (Scalar)
open Shell (δ)
variable {ν : State} {F : Frame} {B C a q x l u v H G r : ℝ} {g : Primitive.Control}
    {S : Shell F.ν B g} {f ω : Point 2 → ℝ} {z : Site}

variable {Y : ℝ → FieldLaw 2} {O : Set (FieldLaw 2)} {T L d : ℝ}

theorem polar_interval (hr : 128 ≤ r*exp F.t) (hl : exp (L-F.t) ≤ r)
    (hd : r ≤ 1/8) :
    L ≤ log (2*((4096*Count.inner (exp F.t) r:ℕ):ℝ)) ∧
      log (Count.inner (exp F.t) (1/8)) ≤ F.t := by
  have h₁ := (Count.inner_bounds hr).2.2
  have h₂ : exp L ≤ r*exp F.t := by rwa [exp_sub,div_le_iff₀ (exp_pos _)] at hl
  obtain ⟨hn,hn',_⟩ := Count.inner_bounds
    (hr.trans (mul_le_mul_of_nonneg_right hd (exp_pos _).le))
  have h₃ : 0 < (Count.inner (exp F.t) (1/8):ℝ) := by exact_mod_cast hn
  have h₄ : 0 < (Count.inner (exp F.t) r:ℝ) := by linarith only [h₁,hr]
  rw [Nat.cast_mul,Nat.cast_ofNat,le_log_iff_exp_le (by positivity),log_le_iff_le_exp h₃]
  exact ⟨by linarith only [h₁,h₂,h₄],by linarith only [hn',exp_pos F.t]⟩

structure Interior (F : Frame) {B : ℝ} {g : Primitive.Control} (S : Shell F.ν B g)
    (u v r : ℝ) : Prop where
  first : u ≤ S.μ*r
  second : v ≤ S.μ*r
  large : (S.N:ℝ) ≤ δ*r*exp F.t
  start : S.E.N ≤ Count.inner (exp F.t) r

theorem Interior.mono (h : F.Interior S u v r) (hd : r ≤ d) : F.Interior S u v d := by
  have h₀ := mul_le_mul_of_nonneg_left hd S.fraction.1.le
  exact ⟨h.first.trans h₀,h.second.trans h₀,
    h.large.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd
      (by unfold δ; norm_num : 0 ≤ δ)) (exp_pos _).le),h.start.trans (inner_mono F.t hd)⟩

theorem Near.restrict (h : F.Near S C a q x l u v d H G f ω)
    (hi : F.Interior S u v r) (hr : 0 < r) (hd : r ≤ d) :
    F.Near S C a q x l u v r H G f ω := by
  have h₀ := mul_le_mul_of_nonneg_left hd zero_le_two
  have h₁ : 0 ≤ S.W := by linarith only [S.wide.2]
  exact ⟨h.chain,h.ready,h.rate,h.slow,h.time,h.inner,h.signal,h.smooth,h.source,
    h.holder,fun z hz => h.oscillation z (hz.trans h₀),fun z hz => h.count z (hz.trans h₀),
    ⟨hr,hd.trans h.radius.2⟩,⟨h.first.1,hi.first⟩,⟨h.second.1,hi.second⟩,
    (mul_le_mul_of_nonneg_left hd h₁).trans h.volume,hi.large,hi.start⟩

theorem Near.sum (h : F.Near S C a q x l u v d H G f ω)
    (hi : F.Interior S u v r) (hr : 0 < r) (hd : r ≤ d)
    (ha : Scalar F.A) (hg : Primitive.Access g F.ν Y O T)
    (ht : T ≤ L) (hl : exp (L-F.t) ≤ r) (hY : ∀ y ∈ Icc L F.t, Y y ∈ O)
    {n : ℕ} {W : Site → ℝ} (hw : F.RadialWindow n r d W) (i : Fin 3) :
    |∑ z ∈ box n, F.ringMoment W i z * F.pair u v z f ω| ≤
      (max (S.polarCost C H G) 0 * a^2) * dyadicCost S.η * d^S.η := by
  have h₀ := (h.restrict hi hr hd).standard.prepared.room
  have h₁ : 1 ≤ S.W := by linarith only [S.wide.2]
  have h₂ := (le_mul_of_one_le_left h.radius.1.le h₁).trans h.volume
  refine hw.series hr hd h₀ (mul_nonneg (le_max_right ..) (sq_nonneg _)) S.small.1 i ?_
  intro b hb w hw'
  have h₃ := h.restrict (hi.mono hb.1) (hr.trans_le hb.1) hb.2
  obtain ⟨h₄,h₅⟩ := polar_interval h₃.standard.prepared.room (hl.trans hb.1) (hb.2.trans h₂)
  exact (h₃.polar ha hw' hg (ht.trans h₄)
    (fun y hy => hY _ ⟨h₄.trans hy.1,hy.2.trans h₅⟩) i).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _))
      (rpow_nonneg (hr.le.trans hb.1) _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end
