module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Semigroup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Scale.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Opposite.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! The two light cones and the double cone between their tips in a vacuum
with a dilation. The modular conjugation of the unit double cone, the
dilation and the heat of the time translation satisfy the radial relations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation
  (Space Speed forward core unit Dilates)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Modular.Table (translation translate_eq)
open UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Pulse
open Set (Ioc image_image image_id)
open Real (exp log)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {T : Translation E} {R : ℝ → Motion E}

/-- Time translation in the unit of time. -/
def clock (T : Translation E) : Flow (Motion E) where
  atTime t := translation T (t • unit)
  add s t := by
    apply LinearIsometryEquiv.ext
    intro x
    change T.op ((s + t) • unit) x = (T.op (s • unit) * T.op (t • unit)) x
    rw [add_smul, T.add]

/-- The dilation with logarithmic parameter. -/
def scaling (h : Speed G T) : Flow (Motion E) := modularFlow (standard h.future.1 h.future.2)

/-- The double cone between the origin and the unit of time. -/
def middle : _root_.Set Point := Axis.Dilation.ball (1/2) (1/2)

private theorem middle_iff (p : Point) :
    p ∈ middle ↔ ‖position p‖ + |time p - 1/2| < 1/2 := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    change ‖position (q + (1/2 : ℝ) • unit)‖ + |time (q + (1/2 : ℝ) • unit) - 1/2| < 1/2
    rw [Axis.Dilation.position_shift, Axis.Dilation.time_shift, add_sub_cancel_right]
    exact hq
  · intro hp
    refine ⟨p + (-(1/2) : ℝ) • unit, ?_, ?_⟩
    · change ‖position (p + (-(1/2) : ℝ) • unit)‖ + |time (p + (-(1/2) : ℝ) • unit)| < 1/2
      rw [Axis.Dilation.position_shift, Axis.Dilation.time_shift, ← sub_eq_add_neg]
      exact hp
    · change p + (-(1/2) : ℝ) • unit + (1/2 : ℝ) • unit = p
      module

private theorem middle_open : IsOpen middle :=
  (Homeomorph.addRight _).isOpenMap _ (Axis.Dilation.core_open _)

private theorem image_shift (h : Speed G T) (S : Space G T R) (a t b : ℝ) {O : _root_.Set Point}
    (hO : IsOpen O) :
    conjugate (clock T a * scaling h t * clock T b) (G.net.alg O) =
      G.net.alg ((fun p => exp t • (p + b • unit) + a • unit) '' O) := by
  have hb : IsOpen ((fun p : Point => p + b • unit) '' O) := (Homeomorph.addRight _).isOpenMap _ hO
  rw [conjugate_mul, conjugate_mul]
  change conjugate (translation T (a • unit)) (conjugate (Axis.Dilation.dilation h.future t)
    (conjugate (translation T (b • unit)) (G.net.alg O))) = _
  rw [translate_eq S.covariant, (h.dilates S).image t _ hb, translate_eq S.covariant, image_image,
    image_image]

private theorem shrink_mem {c s : ℝ} (hc : c ∈ Ioc (0:ℝ) 1) (hs : s = 0 ∨ s = 1) {p : Point}
    (hp : p ∈ middle) : c • (p + (-s) • unit) + s • unit ∈ middle := by
  rw [middle_iff] at hp ⊢
  rw [Axis.Dilation.position_shift, Axis.Dilation.time_shift, position_smul, time_smul,
    Axis.Dilation.position_shift, Axis.Dilation.time_shift, norm_smul, Real.norm_of_nonneg hc.1.le]
  have h₁ : |c * (time p + -s) + s - 1/2| ≤ c * |time p - 1/2| + (1 - c) * (1/2) := by
    have he : c * (time p + -s) + s - 1/2 = c * (time p - 1/2) + (1 - c) * (s - 1/2) := by ring
    rw [he]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos hc.1]
    · rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hc.2)]
      refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hc.2)
      rcases hs with rfl | rfl <;> norm_num
  have h₂ := mul_lt_mul_of_pos_left hp hc.1
  linarith

/-- The three regions satisfy all relations of covariant cones. -/
theorem cones (h : Speed G T) (S : Space G T R) :
    Cones G.vacuum (G.net.alg forward) (G.net.alg ((fun p => p + (1:ℝ) • unit) '' Axis.Dilation.backward))
      (G.net.alg middle) (scaling h) (clock T) := by
  have hp : StandardAt (G.net.alg ((fun p => p + (1:ℝ) • unit) '' Axis.Dilation.backward)) G.vacuum :=
    h.past.transport (u := clock T 1) (S.fixed _) (translate_eq S.covariant _ _)
  have he (t : ℝ) (ht : 0 ≤ t) : exp (-t) ∈ Ioc (0:ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩
  refine ⟨h.future, hp, h.ball _ _ (by norm_num), fun t v => ?_, fun t => rfl, fun t => ?_, ?_, ?_,
    fun t ht => ?_, fun t ht => ?_⟩
  · apply LinearIsometryEquiv.ext
    intro x
    change Axis.Dilation.dilation h.future t (T.op (v • unit) x) =
      T.op ((exp t * v) • unit) (Axis.Dilation.dilation h.future t x)
    rw [Axis.Dilation.dilation_translate S, smul_smul]
  · have hc := unitary_covariant h.past.1 h.past.2 (U := clock T 1)
      (translate_eq S.covariant _ _) (S.fixed _) hp.1 hp.2 t
    have hr : unitary (standard h.past.1 h.past.2) t = scaling h (-t) := by
      apply LinearIsometryEquiv.ext
      intro x
      have := h.opposite S (-t) x
      rwa [neg_neg] at this
    rw [hc, hr, (clock T).neg]
  · refine G.net.mono fun p hp => ?_
    rw [middle_iff] at hp
    change ‖position p‖ < time p
    linarith [neg_abs_le (time p - 1/2)]
  · refine G.net.mono fun p hp => ⟨p + (-1 : ℝ) • unit, ?_, ?_⟩
    · rw [middle_iff] at hp
      change ‖position (p + (-1 : ℝ) • unit)‖ < -time (p + (-1 : ℝ) • unit)
      rw [Axis.Dilation.position_shift, Axis.Dilation.time_shift]
      linarith [le_abs_self (time p - 1/2)]
    · change p + (-1 : ℝ) • unit + (1 : ℝ) • unit = p
      module
  · have hs := image_shift h S 0 (-t) 0 middle_open
    rw [(clock T).zero, one_mul, mul_one] at hs
    rw [hs]
    refine G.net.mono ?_
    rintro _ ⟨p, hp, rfl⟩
    simpa only [neg_zero] using shrink_mem (he t ht) (Or.inl rfl) hp
  · rw [image_shift h S 1 (-t) (-1) middle_open]
    refine G.net.mono ?_
    rintro _ ⟨p, hp, rfl⟩
    exact shrink_mem (he t ht) (Or.inr rfl) hp

/-- The concentric double cone of radius r. -/
def disk (G : Ground E) (r : ℝ) : VonNeumannAlgebra E := G.net.alg (core r)

theorem disk_standard (h : Speed G T) {r : ℝ} (hr : 0 < r) : StandardAt (disk G r) G.vacuum := by
  have he := h.ball 0 r hr
  rwa [Axis.Dilation.ball, show (fun p : Point => p + (0:ℝ) • unit) = id by
    ext p : 1
    simp, image_id] at he

theorem disk_dilate (h : Speed G T) (S : Space G T R) (t r : ℝ) :
    conjugate (scaling h t) (disk G r) = disk G (exp t * r) := by
  have hs := image_shift h S 0 t 0 (Axis.Dilation.core_open r)
  rw [(clock T).zero, one_mul, mul_one] at hs
  rw [disk, hs, disk]
  congr 1
  ext p
  have hp := Real.exp_pos t
  constructor
  · rintro ⟨q, hq, rfl⟩
    change ‖position (exp t • (q + (0:ℝ) • unit) + (0:ℝ) • unit)‖ +
      |time (exp t • (q + (0:ℝ) • unit) + (0:ℝ) • unit)| < exp t * r
    rw [zero_smul, add_zero, add_zero, position_smul, time_smul, norm_smul, abs_mul,
      Real.norm_of_nonneg hp.le, abs_of_pos hp, ← mul_add]
    exact mul_lt_mul_of_pos_left hq hp
  · intro hq
    refine ⟨(exp t)⁻¹ • p, ?_, ?_⟩
    · change ‖position ((exp t)⁻¹ • p)‖ + |time ((exp t)⁻¹ • p)| < r
      rw [position_smul, time_smul, norm_smul, abs_mul, Real.norm_of_nonneg (inv_pos.mpr hp).le,
        abs_of_pos (inv_pos.mpr hp), ← mul_add, inv_mul_lt_iff₀ hp]
      exact hq
    · simp only [zero_smul, add_zero]
      rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]

/-- The conjugation of the unit double cone. -/
def inversion (h : Speed G T) := mirror (disk_standard h one_pos)

/-- The radial relations of a vacuum with a dilation. -/
theorem heats (h : Speed G T) (S : Space G T R) :
    Heats (inversion h) (scaling h) (UniqueCFT.Entropy.Pressure.heat S.clock) := by
  have hc := cones h S
  have he : conjugate (clock T (-1) * scaling h (log 2)) (G.net.alg middle) = disk G 1 := by
    have hs := image_shift h S (-1) (log 2) 0 middle_open
    rw [(clock T).zero, mul_one, Real.exp_log two_pos] at hs
    rw [hs, disk]
    congr 1
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [middle_iff] at hq
      change ‖position ((2:ℝ) • (q + (0:ℝ) • unit) + (-1:ℝ) • unit)‖ +
        |time ((2:ℝ) • (q + (0:ℝ) • unit) + (-1:ℝ) • unit)| < 1
      rw [zero_smul, add_zero, Axis.Dilation.position_shift, Axis.Dilation.time_shift, position_smul,
        time_smul, norm_smul, Real.norm_of_nonneg zero_le_two,
        show 2 * time q + -1 = 2 * (time q - 1/2) by ring, abs_mul, abs_of_pos two_pos]
      linarith
    · intro hp
      refine ⟨(1/2 : ℝ) • (p + (1:ℝ) • unit), ?_, ?_⟩
      · rw [middle_iff, position_smul, time_smul, Axis.Dilation.position_shift,
          Axis.Dilation.time_shift, norm_smul, Real.norm_of_nonneg (by norm_num),
          show 1/2 * (time p + 1) - 1/2 = 1/2 * time p by ring, abs_mul, abs_of_pos (by norm_num)]
        have hq : ‖position p‖ + |time p| < 1 := hp
        linarith
      · change (2:ℝ) • ((1/2 : ℝ) • (p + (1:ℝ) • unit) + (0:ℝ) • unit) + (-1:ℝ) • unit = p
        module
  exact (hc.exchanges (fun t => unitary_vacuum _ _ t) (fun t => S.fixed _)
    (disk_standard h one_pos) he).heats (fun t x => rfl)
      (fun t x => DFunLike.congr_fun (S.clock_continues t) x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
