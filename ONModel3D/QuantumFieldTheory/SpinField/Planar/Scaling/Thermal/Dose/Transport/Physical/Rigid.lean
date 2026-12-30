module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Vacuum
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Radial
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Vacuum
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Semigroup
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A vacuum unitary that preserves the algebras of all concentric disks commutes with
the dilation, with the translations of the time axis and with the heat. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation
  (Space Speed forward core unit)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Pulse
open UniqueCFT.Diamond.Domain
open UniqueCFT.Entropy.PulseWord.Algebra
open Filter
open Real (exp log)
open scoped Topology

section Group

variable {G : Type*} [Group G] {l u k m s : Flow G} (h : Triangle l u k m s)
include h

/-- One element of the modular group of the symmetric interval. -/
private theorem symmetric_edge : (u (-1) * l (log 2)) * m (log 2) * (u (-1) * l (log 2))⁻¹ =
    k (1/3) * u (3/8) * l (2 * log (3/4) + log 2) := by
  have h₁ : m (log 2) = k (1/2) * l (log 2) := by
    rw [h.left, Real.exp_neg, Real.exp_log two_pos]
    norm_num
  have h₂ : l (log 2) * k (1/2) = k (1/4) * l (log 2) := by
    rw [h.down, Real.exp_neg, Real.exp_log two_pos]
    norm_num
  have h₃ : l (log 2) * u 1 = u 2 * l (log 2) := by
    rw [h.up, Real.exp_log two_pos, mul_one]
  have h₄ : u (-1) * k (1/4) = k (1/3) * u (-(3/4)) * l (2 * log (3/4)) := by
    have := h.exchange (v := -1) (w := 1/4) (by norm_num)
    rwa [show (1:ℝ) + -1 * (1/4) = 3/4 by norm_num, show (1/4:ℝ) / (3/4) = 1/3 by norm_num,
      show (3/4:ℝ) * -1 = -(3/4) by norm_num] at this
  have h₅ : l (2 * log (3/4)) * u 2 = u (9/8) * l (2 * log (3/4)) := by
    rw [h.up, two_mul, Real.exp_add, Real.exp_log (by norm_num)]
    norm_num
  have h₆ : (u (-1) * l (log 2))⁻¹ = (l (log 2))⁻¹ * u 1 := by rw [mul_inv_rev, ← u.neg, neg_neg]
  calc
    _ = u (-1) * (l (log 2) * k (1/2)) * (l (log 2) * (l (log 2))⁻¹) * u 1 := by
      rw [h₁, h₆]
      simp only [mul_assoc]
    _ = u (-1) * k (1/4) * (l (log 2) * u 1) := by rw [h₂, mul_inv_cancel, mul_one]; simp only [mul_assoc]
    _ = k (1/3) * u (-(3/4)) * (l (2 * log (3/4)) * u 2) * l (log 2) := by rw [h₃, h₄]; simp only [mul_assoc]
    _ = k (1/3) * (u (-(3/4)) * u (9/8)) * (l (2 * log (3/4)) * l (log 2)) := by
      rw [h₅]
      simp only [mul_assoc]
    _ = _ := by
      rw [← u.add, ← l.add]
      norm_num

/-- Commuting with the dilation and with the symmetric interval gives products of two
shifts, one of which is as small as desired. -/
private theorem small_shift {g : G} (hl : ∀ t, Commute g (l t))
    (hm : Commute g ((u (-1) * l (log 2)) * m (log 2) * (u (-1) * l (log 2))⁻¹)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Commute g (k (a⁻¹ * (1/3)) * u ((a - b) * (3/8)) * k (-(b⁻¹ * (1/3)))) := by
  have h₀ : Commute g (k (1/3) * u (3/8)) := by
    have h₁ := hm.mul_right (hl (2 * log (3/4) + log 2)).inv_right
    rwa [symmetric_edge h, mul_assoc, mul_inv_cancel, mul_one] at h₁
  have hc {c : ℝ} (hc : 0 < c) : Commute g (k (c⁻¹ * (1/3)) * u (c * (3/8))) := by
    have h₁ := ((hl (log c)).mul_right h₀).mul_right (hl (log c)).inv_right
    have h₂ : l (log c) * (k (1/3) * u (3/8)) * (l (log c))⁻¹ = k (c⁻¹ * (1/3)) * u (c * (3/8)) := by
      rw [← mul_assoc, h.down, mul_assoc (k _), h.up, Real.exp_neg, Real.exp_log hc]
      simp only [mul_assoc, mul_inv_cancel, mul_one]
    rwa [h₂] at h₁
  have h₁ := (hc ha).mul_right (hc hb).inv_right
  rwa [mul_inv_rev, ← mul_assoc, mul_assoc (k _), ← u.neg, ← u.add, ← k.neg, ← sub_eq_add_neg, ← sub_mul] at h₁

end Group

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem slide {k : Flow (Motion E)} (hk : ∀ x, Continuous fun t => k t x) {a : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) {f : ℕ → E} {x : E} (hf : Tendsto f atTop (𝓝 x)) :
    Tendsto (fun n => k (a n) (f n)) atTop (𝓝 x) := by
  have h₁ : Tendsto (fun n => k (a n) (f n - x)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [LinearIsometryEquiv.norm_map]
    exact tendsto_iff_norm_sub_tendsto_zero.mp hf
  have h₂ : Tendsto (fun n => k (a n) x) atTop (𝓝 x) := by
    have := ((hk x).tendsto 0).comp ha
    rwa [k.zero] at this
  have h₃ := h₁.add h₂
  simp only [map_sub, sub_add_cancel, zero_add] at h₃
  exact h₃

omit [CompleteSpace E] in
/-- The limit of small shifts is the translation. -/
private theorem translate_commute {l u k m s : Flow (Motion E)} (h : Triangle l u k m s)
    (hk : ∀ x, Continuous fun t => k t x) {g : Motion E} (hl : ∀ t, Commute g (l t))
    (hm : Commute g ((u (-1) * l (log 2)) * m (log 2) * (u (-1) * l (log 2))⁻¹)) (v : ℝ) : Commute g (u v) := by
  have hp {c : ℝ} (hc : 0 < c) : Commute g (u (c * (3/8))) := by
    apply LinearIsometryEquiv.ext
    intro x
    have hb (n : ℕ) : (0:ℝ) < (n:ℝ) + 1 := by positivity
    have h₀ : Tendsto (fun n : ℕ => ((n:ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h₁ : Tendsto (fun n : ℕ => ((n:ℝ) + 1 + c)⁻¹ * (1/3)) atTop (𝓝 0) := by
      have : Tendsto (fun n : ℕ => ((n:ℝ) + 1 + c)⁻¹) atTop (𝓝 0) :=
        squeeze_zero (fun n => (inv_pos.mpr (add_pos (hb n) hc)).le)
          (fun n => inv_anti₀ (hb n) (by linarith)) h₀
      have := this.mul_const (1/3)
      rwa [zero_mul] at this
    have h₂ : Tendsto (fun n : ℕ => -(((n:ℝ) + 1)⁻¹ * (1/3))) atTop (𝓝 0) := by
      have := (h₀.mul_const (1/3)).neg
      rwa [zero_mul, neg_zero] at this
    have hlim (y : E) : Tendsto (fun n : ℕ => k (((n:ℝ) + 1 + c)⁻¹ * (1/3)) (u (c * (3/8))
        (k (-(((n:ℝ) + 1)⁻¹ * (1/3))) y))) atTop (𝓝 (u (c * (3/8)) y)) :=
      slide hk h₁ (((u (c * (3/8))).continuous.tendsto y).comp (slide hk h₂ tendsto_const_nhds))
    refine tendsto_nhds_unique ((g.continuous.tendsto _).comp (hlim x)) ((hlim (g x)).congr fun n => ?_)
    have h₃ := small_shift h hl hm (add_pos (hb n) hc) (hb n)
    rw [add_sub_cancel_left] at h₃
    exact (DFunLike.congr_fun h₃.eq x).symm
  rcases lt_trichotomy v 0 with hv | hv | hv
  · have h₁ := (hp (c := -v * (8/3)) (by linarith)).inv_right
    rwa [← u.neg, show -(-v * (8/3) * (3/8)) = v by ring] at h₁
  · rw [hv, u.zero]
    exact .one_right g
  · have h₁ := hp (c := v * (8/3)) (by linarith)
    rwa [show v * (8/3) * (3/8) = v by ring] at h₁

omit [CompleteSpace E] in
/-- Commuting with a unitary group with positive generator gives commuting with its heat. -/
private theorem heat_commute {B : TubeAxis E} {g : Motion E} (h : ∀ (t : ℝ) x, g (B.act t x) = B.act t (g x))
    {a : ℝ} (ha : 0 ≤ a) (x : E) :
    g (UniqueCFT.Entropy.Pressure.heat B a x) = UniqueCFT.Entropy.Pressure.heat B a (g x) := by
  refine ext_inner_left ℂ fun y => ?_
  have h₁ (z : E) : inner ℂ y (g z) = inner ℂ (g.symm y) z := by
    rw [← g.symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply]
  rw [h₁]
  have hy : ‖g.symm y‖ = ‖y‖ := g.symm.norm_map y
  have hx : ‖g x‖ = ‖x‖ := g.norm_map x
  have h₂ := coefficient B (g.symm y) x
  have h₃ := coefficient B y (g x)
  rw [hy] at h₂
  rw [hx] at h₃
  exact h₂.unique h₃ (fun t => by rw [← h₁, h]) (by simpa using ha)

variable {G : Ground E} {T : Translation E} {R : ℝ → Motion E}

private theorem middle_disk (h : Speed G T) (S : Space G T R) :
    conjugate (clock T (-1) * scaling h (log 2)) (G.net.alg middle) = disk G 1 := by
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

/-- A vacuum unitary that preserves all concentric disks. -/
theorem rigid (h : Speed G T) (S : Space G T R) {w : Motion E} (hw : w G.vacuum = G.vacuum)
    (hd : ∀ ρ, 0 < ρ → conjugate w (disk G ρ) = disk G ρ) :
    (∀ t x, w (scaling h t x) = scaling h t (w x)) ∧ ∀ a, 0 ≤ a → ∀ x,
      w (UniqueCFT.Entropy.Pressure.heat S.clock a x) = UniqueCFT.Entropy.Pressure.heat S.clock a (w x) := by
  have hv (t : ℝ) : scaling h t G.vacuum = G.vacuum := unitary_vacuum _ _ t
  have hm {ρ : ℝ} (hρ : 0 < ρ) (x : E) : (mirror (disk_standard h hρ)).act (w x) =
      w ((mirror (disk_standard h hρ)).act x) :=
    mirror_transport (disk_standard h hρ) (disk_standard h hρ) hw (hd ρ hρ) x
  have hj (t : ℝ) (x : E) : (mirror (disk_standard h (Real.exp_pos t))).act (scaling h t x) =
      scaling h t ((mirror (disk_standard h one_pos)).act x) :=
    mirror_transport (disk_standard h one_pos) (disk_standard h (Real.exp_pos t)) (hv t)
      (by rw [disk_dilate h S, mul_one]) x
  have hs : ∀ t x, w (scaling h t x) = scaling h t (w x) := by
    have key (t : ℝ) (x : E) : scaling h (t + t) x = (mirror (disk_standard h (Real.exp_pos t))).act
        ((mirror (disk_standard h one_pos)).act x) := by
      have h₁ := hj t (scaling h (-t) ((inversion h).act x))
      have h₂ := (heats h S).flip (-t) x
      rw [Heats.dilate_add, add_neg_cancel, (scaling h).zero] at h₁
      refine Eq.trans ?_ h₁.symm
      change _ = scaling h t ((inversion h).act (scaling h (-t) ((inversion h).act x)))
      rw [h₂, neg_neg, Heats.dilate_add]
    intro t x
    have h₁ := key (t/2)
    rw [add_halves] at h₁
    rw [h₁, h₁, hm one_pos, hm (Real.exp_pos _)]
  refine ⟨hs, fun a ha x => heat_commute (fun t y => ?_) ha x⟩
  have hc := cones h S
  obtain ⟨k, s, htri, -, A, hA⟩ := hc.triangle
  have hk (x : E) : Continuous fun t => k t x := by
    have h₁ : Continuous fun t : ℝ => A.act ((-t : ℝ) : ℂ) x :=
      (A.upper x).cont.comp_continuous (Complex.continuous_ofReal.comp continuous_neg) fun t => by simp
    refine h₁.congr fun t => ?_
    rw [hA, neg_neg]
  have hc₀ : (clock T (-1) * scaling h (log 2)) G.vacuum = G.vacuum := by
    change clock T (-1) (scaling h (log 2) G.vacuum) = _
    rw [hv]
    exact S.fixed _
  have hl (t : ℝ) : Commute w (scaling h t) := LinearIsometryEquiv.ext fun x => hs t x
  have he := unitary_covariant hc.middle.1 hc.middle.2 (U := clock T (-1) * scaling h (log 2)) (middle_disk h S) hc₀
    (disk_standard h one_pos).1 (disk_standard h one_pos).2 (log 2)
  have hf := unitary_covariant (disk_standard h one_pos).1 (disk_standard h one_pos).2 (U := w) (hd 1 one_pos) hw
    (disk_standard h one_pos).1 (disk_standard h one_pos).2 (log 2)
  have hg : Commute w (unitary (standard (disk_standard h one_pos).1 (disk_standard h one_pos).2) (log 2)) := by
    change w * _ = _ * w
    nth_rewrite 2 [hf]
    rw [mul_assoc, inv_mul_cancel, mul_one]
  rw [he] at hg
  have hu := translate_commute htri hk hl hg t
  rw [S.clock_continues]
  exact DFunLike.congr_fun hu.eq y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
