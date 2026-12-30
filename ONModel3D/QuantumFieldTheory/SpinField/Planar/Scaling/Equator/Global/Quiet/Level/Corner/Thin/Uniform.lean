module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Thin.Cross
import UniqueCFT.Entropy.Pulse.NotchCompare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The estimate on a thin opening is uniform in its shape and in the
testing algebra. Reflecting the straight cut changes the direction of
the advance, retaining the same charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Thin

open Set
open Arm.Slot.Step.Jump
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse
open UniqueCFT.Entropy UniqueCFT.Entropy.Pulse
open PulseWord.Algebra
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open scoped ENNReal ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {a w W h r c : ℝ} {A B : Set ℂ}

open Filter Loop.Time
open scoped Topology

variable {t : ℕ → ℝ} {V : Filter Light.Index} {m b x ε : ℝ} {k : ℝ≥0∞}

/-- A pair of straight-edge tests, usable on either side. -/
def Sides (G : Ground H) (A B : Set ℂ) (k : ℝ≥0∞) : Prop :=
  ((∀ z ∈ A, z.im < 0) → Advance G.vacuum (G.net.cut 0)
    (join (G.net.cut 0) (planeNet G.net A)) (planeNet G.net B) k) ∧
  ((∀ z ∈ A, 0 < z.im) → Advance G.vacuum (G.net.cut 0).commutant
    (join (G.net.cut 0).commutant (planeNet G.net A)) (planeNet G.net B) k)

theorem Sides.increase (d : Sides G A B k) {l : ℝ≥0∞} (hl : k ≤ l) : Sides G A B l := by
  have inc {P Q Y : VonNeumannAlgebra H} (h : Advance G.vacuum P Q Y k) : Advance G.vacuum P Q Y l :=
    ⟨h.mono,h.apart,fun h₁ => (h.out h₁).trans hl,fun h₁ => (h.inward h₁).trans hl⟩
  exact ⟨fun h => inc (d.1 h),fun h => inc (d.2 h)⟩

theorem Margin.sides [TopologicalSpace.SeparableSpace H] (q : Lower.Source G t V)
    (d : Margin a m h r) (ha : IsOpen A) (hb : IsOpen B)
    (hx : ∀ z ∈ A, |z.re| < a ∧ |z.im| < h) (hy : Remote B a m h) :
    Sides G A B (fee G (a+10*m) (a+12*m) (r*(3*h)) + fee G (a+3*m) (a+5*m) (r*(3*h))) := by
  constructor
  · exact fun h₁ => d.cross q hb hy fun z hz =>
      ⟨(hx z hz).1,(abs_lt.mp (hx z hz).2).1,h₁ z hz⟩
  intro h₁
  have h₂ : conj ⁻¹' A ⊆ strip a (-h) 0 := by
    intro z hz
    have h₂ := hx (conj z) hz
    refine ⟨h₂.1,?_,?_⟩
    · exact neg_lt.mp (abs_lt.mp h₂.2).2
    · exact neg_pos.mp (h₁ (conj z) hz)
  have h₃ : Remote (conj ⁻¹' B) a m h := by
    intro z hz
    simpa using hy (conj z) hz
  have h₄ := d.cross q (hb.preimage Complex.continuous_conj) h₃ h₂
  have h₅ := h₄.image q.unit (mirror G.base) (modularConjugation_vacuum G.base.1 G.base.2)
  have hm : (mirror G.base).image (G.net.cut 0) = (G.net.cut 0).commutant :=
    conjugation_image G.base.1 G.base.2
  rwa [(mirror G.base).image_join,hm,← reflected_window q.motion ha,← reflected_window q.motion hb,
    (mirror G.base).image_twice,(mirror G.base).image_twice] at h₅

private theorem Sides.offset (K : Kinematics G) (hΩ : ‖G.vacuum‖ = 1) (x : ℝ)
    (ha : IsOpen A) (hb : IsOpen B)
    (d : Sides G ((fun z => z+(x:ℂ)) ⁻¹' A) ((fun z => z+(x:ℂ)) ⁻¹' B) k) :
    Sides G A B k := by
  let u := K.system.weyl.op (-x) 0
  have hu : u G.vacuum = G.vacuum := K.vacuum_weyl _ _
  have hv : u⁻¹ G.vacuum = G.vacuum :=
    (congrArg u.symm hu.symm).trans (u.symm_apply_apply _)
  have hi : conjugate u⁻¹ (G.net.cut 0) = G.net.cut 0 := by
    have hh : conjugate u (G.net.cut 0) = G.net.cut 0 := K.system.horizontal _
    exact (congrArg (conjugate u⁻¹) hh.symm).trans (conjugate_inv _ _)
  have hwin {E : Set ℂ} (ho : IsOpen E) :
      conjugate u⁻¹ (planeNet G.net ((fun z => z + (x:ℂ)) ⁻¹' E)) = planeNet G.net E := by
    have he : conjugate u (planeNet G.net E) = planeNet G.net ((fun z => z+(x:ℂ)) ⁻¹' E) := Capped.plane_move K.system x ho
    rw [← he,conjugate_inv]
  constructor
  · intro h
    have h₁ := (d.1 fun z hz => by simpa using h (z+(x:ℂ)) hz).conjugate hΩ _ hv
    rwa [conjugate_join,hi,hwin ha,hwin hb] at h₁
  · intro h
    have h₁ := (d.2 fun z hz => by simpa using h (z+(x:ℂ)) hz).conjugate hΩ _ hv
    rwa [conjugate_join,← conjugate_commutant,hi,hwin ha,hwin hb] at h₁

/-- Uniform control of both directions above any interval, with a fixed
horizontal gap and a common upper bound on the thickness. -/
theorem sides [TopologicalSpace.SeparableSpace H] (q : Lower.Source G t V) (p : Boxes G)
    (ha : 0 < a) (hb : a < b) (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (x : ℝ) (A B : Set ℂ), IsOpen A → IsOpen B →
      (∀ z ∈ A, |z.re-x| < a ∧ |z.im| < c*h) →
      (∀ z ∈ B, b < |z.re-x| ∧ |z.im| < c*h) → Sides G A B (ENNReal.ofReal (ε*h)) := by
  let m := (b-a)/16
  have hm : 0 < m := div_pos (sub_pos.mpr hb) (by norm_num)
  let e := 3*c^2/m
  have he : 0 < e := by unfold e; positivity
  have ha₁ := p (w := a+10*m) (W := a+12*m) (by positivity) (by linarith only [hm]) he (half_pos hε)
  have ha₂ := p (w := a+3*m) (W := a+5*m) (by positivity) (by linarith only [hm]) he (half_pos hε)
  filter_upwards [self_mem_nhdsWithin,ha₁,ha₂,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (div_pos hm hc))] with h hh h₁ h₂ hh'
  intro x A B ho hp hA hB
  have hpos : 0 < h := hh
  have hch : 0 < c*h := mul_pos hc hpos
  have d : Margin a m (c*h) (c*h/m) :=
    ⟨ha,hm,div_pos hch hm,(div_lt_one hm).mpr ((lt_div_iff₀' hc).mp hh'),(div_mul_cancel₀ _ hm.ne').symm⟩
  have ht : Continuous (fun z : ℂ => z+(x:ℂ)) := continuous_id.add continuous_const
  refine Sides.offset q.motion q.unit x ho hp
    ((d.sides q (ho.preimage ht) (hp.preimage ht) ?_ ?_).increase ?_)
  · intro z hz
    simpa using hA (z+(x:ℂ)) hz
  · intro z hz
    rw [show a+16*m = b by unfold m; ring]
    simpa using and_comm.mp (hB (z+(x:ℂ)) hz)
  · rw [show c*h/m * (3*(c*h)) = e*h^2 by unfold e; ring]
    refine (add_le_add h₁ h₂).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),← add_mul,add_halves]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Thin
