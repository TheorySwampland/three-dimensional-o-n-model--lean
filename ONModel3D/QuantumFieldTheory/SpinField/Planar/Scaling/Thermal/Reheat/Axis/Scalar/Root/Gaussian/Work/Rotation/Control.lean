module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Marked.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Rotation.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Rotation.Varied

/-! Uniform control of a marked thermal table and its variations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Chain.Marked

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Chain
open QFTInfra.Foundation Matrix MeasureTheory
open Critical NonGaussian Scaling Filter
open Response (mesh mesh_val)
open scoped ContDiff Topology
open Stress.Fixed.Construction.Mesh.Chain.Variation
open Stress.Fixed.Construction.Mesh.Chain.Marked (Fits Mild)

variable {β : ℝ}
variable {P : Plan} {C : Channel} {R N : ℝ} {L j : ℕ}

namespace Room

variable (h : Room β P R N L)

include h

theorem sensor_small (hc : Fits C R L j) (Q : StatisticalMechanics.PhaseDiagram.SpinGroup 3)
    (v : Point 2) :
    Posterior.Controlled P.law (L : ℝ)⁻¹ L
      (((P.sensor C).move Q v).signal P.window P.law P.k) := by
  have hp : 0 < (L : ℝ) := by linarith only [h.schedule.size]
  exact (Rotation.Sensor.controlled ((P.sensor C).move Q v) P.window h.schedule.control.free h.schedule.kmin
    (h.length hc) hc.height).weaken (by positivity)
    ((inv_le_iff_one_le_mul₀ hp).mpr (by linarith only [h.schedule.rate]))
    h.schedule.budget

theorem static_small (hc : Fits C R L j) :
    Posterior.Controlled P.law (L : ℝ)⁻¹ L ((P.sensor C).signal P.window P.law P.k) := by
  have he : (P.sensor C).move 1 0 = P.sensor C := by
    simp [Mesh.Rotation.Sensor.move, turn_identity]
  simpa only [he] using h.sensor_small hc 1 0

theorem signal_mild (hc : Fits C R L j) (hj : j ≤ 3) : Mild P.law L (P.signal C) := by
  rw [← h.exact_signal hc hj]
  have hp : 0 < (L : ℝ) := by linarith only [h.schedule.size]
  have he : (L : ℝ) ≤ Real.exp (13 * L) := by
    linarith only [Real.add_one_le_exp (13 * L), hp]
  refine (h.static_small hc).weaken (Real.exp_pos _).le ?_ he
  rw [neg_mul, Real.exp_neg]
  exact inv_anti₀ hp he

theorem sample_mild (hc : Fits C R L j) (f : C(Point 2, ℝ))
    (hs : ∀ y, f y ≠ 0 → ‖y‖ ≤ 1)
    (hb : ∀ y, |f y| ≤ Real.exp (2 * L) ^ 3 * motionPrice P.window P.k) :
    Mild P.law L ⇑(Variation.sample P.law P.cutoff P.k C.length C.height (P.center C) C.color f) := by
  let D := Real.exp (2 * L) ^ 3
  have hd : 1 ≤ D := one_le_pow₀ h.regular.growth

  have hh := (Variation.controlled_sample_div (f := f) (r := P.cutoff) h.schedule.control.free
    h.schedule.kmin (h.length hc) hc.height (Or.inl rfl) hs h.regular.price_pos.le
    (zero_lt_one.trans_le hd) hb (P.center C) C.color).of_div hd
      (le_max_of_le_left (by norm_num))
  have he : Real.exp L * D ^ 2 = Real.exp (13 * L) := by
    unfold D
    rw [← pow_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    norm_num
    ring
  refine hh.weaken (Real.exp_pos _).le ?_
    ((mul_le_mul_of_nonneg_right h.regular.budget (sq_nonneg _)).trans_eq he)
  rw [neg_mul, Real.exp_neg]
  have hp := Signal.rate_pos (sampleVariance P.k (motionPrice P.window P.k))
  rw [inv_le_comm₀ (Real.exp_pos _) (div_pos hp (by positivity : 0 < D ^ 2)), inv_div, div_eq_mul_inv,
    mul_comm]
  exact (mul_le_mul_of_nonneg_right h.regular.rate (sq_nonneg _)).trans_eq he

theorem first_mild (hc : Fits C R L j) (hj : j ≤ 3) (a : Chain.Label) :
    Mild P.law L (P.first C a) := by
  let X := Response.Root.dilate (P.ratio C) (Chain.probe a)
  refine h.sample_mild hc (firstFunction P.window P.k C.frame (P.ratio C • C.pos) X)
    (fun _ hx => generator_support hx) (fun y => ?_)
  have hk : 0 ≤ P.k := by linarith only [h.schedule.kmin]
  have hb : firstPrice P.window P.k ≤ motionPrice P.window P.k :=
    (le_max_right _ _).trans (le_max_left _ _)
  refine (generator_bound P.window hk C.frame (h.speed hc hj a) y).trans ?_
  rw [mul_comm]
  exact mul_le_mul (le_self_pow₀ h.regular.growth (by decide)) hb
    (firstPrice_pos _ hk).le (by positivity)

theorem second_mild (hc : Fits C R L j) (hj : j ≤ 3) (a b : Chain.Label) :
    Mild P.law L (P.second C a b) := by
  refine h.sample_mild hc (scaledSecond P.window P.k C.frame C.pos (P.ratio C) a b)
    (fun _ hx => orderedProfile_support hx) (fun y => ?_)
  have hk : 0 ≤ P.k := by linarith only [h.schedule.kmin]
  have hb : secondPrice P.window P.k ≤ motionPrice P.window P.k :=
    (le_max_left _ _).trans (le_max_right _ _)

  refine (orderedProfile_bound P.window hk C.frame (h.speed hc hj a) (h.speed hc hj b) y).trans ?_
  rw [mul_assoc, ← sq, mul_comm]
  exact mul_le_mul (pow_le_pow_right₀ h.regular.growth (by decide)) hb
    (secondPrice_pos _ hk).le (by positivity)

end Room

structure Prepared (β : ℝ) {I : Type} (S : Layout I) (P : Plan) (R N : ℝ) (L j : ℕ) : Prop where
  base : Room β P R N L
  room : ∀ u, Room β (P.tuned (S.template u)) R N L
  fits : ∀ u, Fits (S.entry u) R L j

namespace Prepared

variable {I : Type} {P : Plan} {S : Layout I} {R N : ℝ} {L j m : ℕ}
    (h : Prepared β S P R N L j)

include h

theorem shift (i : I) (a : Chain.Label) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Prepared β (S.shift i a t) P R N L (j + 1) where
  base := h.base
  room := h.room
  fits u := by
    by_cases hu : u.1 = i
    · rw [S.shift_at hu]
      exact (h.fits u).shift a ht
    rw [S.shift_other hu]
    exact (h.fits u).mono (Nat.le_succ _)

variable [Fintype I]

theorem compare (hj : j ≤ 2) (hm : (Fintype.card (I × Fin 2) : ℝ) ≤ L)
    (a : Chain.Label) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Report.Comparison P.law
      (fun u => ((P.tuned (S.template u)).signalPath (S.entry u) a).val t)
      (fun u => ((P.tuned (S.template u)).signalPath (S.entry u) a).val 0) L := by
  let A (u : I × Fin 2) := P.tuned (S.template u)
  let g := spin a t
  let v := P.shift a t
  have hs := h.base.schedule
  have hd : ((L ^ 18 : ℕ) : ℝ) ≤ 2 * N := by
    rw [Nat.cast_pow]
    linarith only [hs.degree, hs.control.large]
  have hi (u) : ((A u).sensor (S.entry u)).Wide R N :=
    (h.room u).wide (h.fits u) (by omega)
  have he := hs.control.varied_moments hs.radius hs.rotation hd (fun u => (A u).window)
    (k := fun u => (A u).k) (fun u => (h.room u).schedule.kmin)
    (fun u => (h.room u).schedule.window) (S := fun u => (A u).sensor (S.entry u)) hi g v

  have h₁ : (fun u => ((P.tuned (S.template u)).signalPath (S.entry u) a).val t) =
      fun u => (((A u).sensor (S.entry u)).move g v).signal (A u).window P.law (A u).k := by
    funext u
    change ((A u).signalPath (S.entry u) a).val t =
      (((A u).sensor (S.entry u)).move (spin a t) ((A u).shift a t)).signal _ _ _
    rw [← Plan.sensor_shift, Plan.signalPath_val _ (S.length u),
      (h.room u).exact_signal ((h.fits u).shift a ht) (by omega)]
  have h₂ : (fun u => ((P.tuned (S.template u)).signalPath (S.entry u) a).val 0) =
      fun u => ((A u).sensor (S.entry u)).signal (A u).window P.law (A u).k := by
    funext u
    rw [Plan.signalPath_val _ (S.length u), Channel.shift_zero,
      (h.room u).exact_signal (h.fits u) (by omega)]
  rw [h₁, h₂]

  have hp : 0 < (L : ℝ) := by linarith only [hs.size]
  exact ⟨hs.size, hm, ⟨(L : ℝ)⁻¹, L, inv_pos.mpr hp, (inv_mul_cancel₀ hp.ne').ge, hp.le,
      le_rfl, fun u => (h.room u).sensor_small (h.fits u) g v,
      fun u => (h.room u).static_small (h.fits u)⟩,
    ⟨_, _, by simp, (Real.exp_pos _).le, Real.exp_le_exp.mpr (neg_le_neg hs.tail), he⟩⟩

theorem regular (hj : j ≤ 2) (hm : (Fintype.card (I × Fin 2) : ℝ) ≤ L) :
    S.Regular P L where
  signal u := (h.room u).signal_modest (h.fits u)
  first u a := (h.room u).first_modest (h.fits u) (by omega) a
  second u a b := (h.room u).second_modest (h.fits u) (by omega) a b
  path u b _ ht := (h.room u).signal_moderate (h.fits u) hj b ht
  moving u a b _ ht := (h.room u).first_moderate (h.fits u) hj a b ht
  compare a _ ht := h.compare hj hm a ht

theorem admissible (hj : j = 0) (hm : (Fintype.card (I × Fin 2) : ℝ) ≤ L) :
    S.Admissible P L where
  base := h.regular (by omega) hm
  once i a _ ht := (h.shift i a ht).regular (by omega) hm
  twice i a _ ht k b _ hu := ((h.shift i a ht).shift k b hu).regular (by omega) hm

end Prepared

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Chain.Marked
end
