module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Height
public import UniqueCFT.Geometry.Cone.Axis
import Mathlib.Tactic.Linarith

/-! The two ends of the time axis. For a heated local vector the readings of
all double cones on the axis have the same energy and the same charge, seen
from the lower tip and, after the wedge reflection, from the upper tip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation

open UniqueCFT.Diamond.Domain UniqueCFT.Geometry.Wedge UniqueCFT.Cap
open UniqueCFT.Geometry.Pulse (time position)
open UniqueCFT.Geometry.Sector UniqueCFT.Entropy.Sector
open UniqueCFT.Geometry.Cone (tilted vertical mean HasCap AxisHeights)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Modular.Table (translation)
open Vacuum (network)
open Filter Set MeasureTheory
open scoped Topology Real InnerProductSpace

local notation "turn" => UniqueCFT.Geometry.Cone.turn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {T : Translation E} {R : ℝ → Motion E} {ρ τ t a s : ℝ} {x : E}

/-- The double cone with lower tip at time s and length a. -/
def tip (s a : ℝ) : Set Point := (fun p => p + s • unit) '' cone (vertical a)

theorem tip_open (s a : ℝ) : IsOpen (tip s a) :=
  (Homeomorph.addRight (s • unit)).isOpenMap _ (isOpen_cone _)

theorem mem_tip (ha : 0 < a) (p : Point) :
    p ∈ tip s a ↔ ‖position p‖ < time p - s ∧ ‖position p‖ < s + a - time p := by
  have h₁ (q : Point) : position (q + s • unit) = position q := by
    apply Complex.ext <;> simp [position, unit]
    ring
  have h₂ (q : Point) : time (q + s • unit) = time q + s := by simp [time, unit]; ring
  constructor
  · rintro ⟨q,hq,rfl⟩
    rw [mem_vertical ha] at hq
    rw [h₁, h₂]
    constructor <;> linarith [hq.1, hq.2]
  · intro h
    obtain ⟨q,rfl⟩ : ∃ q, q + s • unit = p := ⟨p - s • unit, sub_add_cancel _ _⟩
    rw [h₁, h₂] at h
    exact ⟨q, (mem_vertical ha q).mpr ⟨by linarith [h.1], by linarith [h.2]⟩, rfl⟩

/-- The scalar reading of a double cone on the time axis. -/
def lineValue (G : Ground E) (x : E) (s a : ℝ) : ℝ := value G.vacuum x (G.net.alg (tip s a))

namespace Space

variable (S : Space G T R) (K : Kinematics G)

include S

private theorem tip_image (s a : ℝ) :
    conjugate (translation T (s • unit)) (G.net.alg (cone (vertical a))) = G.net.alg (tip s a) :=
  UniqueCFT.Modular.Table.translate_eq S.covariant _ _

theorem tip_standard (s : ℝ) (ha : 0 < a) : StandardAt (G.net.alg (tip s a)) G.vacuum := by
  rw [← S.tip_image]
  refine StandardAt.transport (standard_region (s := a) (a := 0) (isOpen_cone _)
    (vertical_nonempty ha) fun p hp => ?_) (S.fixed _) rfl
  rw [mem_vertical ha] at hp
  have hi := abs_le.mp (Complex.abs_im_le_norm (position p))
  have h₁ : p.1 = (position p).im - time p := by simp [position, time]; ring
  have h₂ : p.2.2 = (position p).im + time p := by simp [position, time]; ring
  constructor <;> linarith [hi.1, hp.1, hp.2]

/-- Double cones longer than the localization region have room on both sides. -/
theorem tip_fits (s : ℝ) (hr : 2*ρ < a) (ha : 0 < a) :
    Fits T (G.net.alg (core ρ)) (G.net.alg (tip s a)) ∧
      Fits T (G.net.alg (core ρ)) (G.net.alg (tip s a)).commutant := by
  constructor
  · refine ⟨(s+a/2) • unit, ?_⟩
    have hc : Continuous fun q : Point => ‖position q‖ + |time q - (s+a/2)| := by fun_prop
    have h₀ : ‖position ((s+a/2) • unit)‖ + |time ((s+a/2) • unit) - (s+a/2)| < a/2 - ρ := by
      have h₁ : position ((s+a/2) • unit) = 0 := by apply Complex.ext <;> simp [position, unit]
      have h₂ : time ((s+a/2) • unit) = s+a/2 := by simp [time, unit]; ring
      rw [h₁, h₂, norm_zero, sub_self, abs_zero]
      linarith
    filter_upwards [(hc.tendsto _).eventually (gt_mem_nhds h₀)] with q hq
    rw [UniqueCFT.Modular.Table.translate_eq S.covariant]
    apply G.net.mono
    rintro _ ⟨p,hp,rfl⟩
    have hp' : ‖position p‖ + |time p| < ρ := hp
    have h₁ : position (p+q) = position p + position q := by
      apply Complex.ext <;> simp [position]; ring
    have h₂ : time (p+q) = time p + time q := by simp [time]; ring
    rw [mem_tip ha, h₁, h₂]
    have hn := norm_add_le (position p) (position q)
    have h₃ := abs_le.mp (le_refl |time p|)
    have h₄ := abs_le.mp (le_refl |time q - (s+a/2)|)
    constructor <;> linarith [h₃.1, h₃.2, h₄.1, h₄.2]
  · refine S.fits_dual (s := s+a) (a := s) (tip_open s a) fun p hp => ?_
    rw [mem_tip ha] at hp
    have hi := abs_le.mp (Complex.abs_im_le_norm (position p))
    have h₁ : p.1 = (position p).im - time p := by simp [position, time]; ring
    have h₂ : p.2.2 = (position p).im + time p := by simp [position, time]; ring
    constructor <;> linarith [hi.1, hp.1, hp.2]

theorem probe_tip (hτ : τ ∈ Ioc (0:ℝ) 1) (hx : Probe S ρ τ x) (s : ℝ) (hr : 2*ρ < a) (ha : 0 < a) :
    Regular G.vacuum x (G.net.alg (tip s a)) :=
  S.probe_regular hτ hx (S.tip_fits s hr ha).1 (S.tip_fits s hr ha).2 (S.tip_standard s ha)

/-- The lower tip moved to the origin. -/
theorem lower_end (h : Regular G.vacuum x (G.net.alg (tip s a))) :
    UniqueCFT.Entropy.Sector.Admits G (T.op (-(s • unit)) x) (vertical a) ∧
      reading G (T.op (-(s • unit)) x) (vertical a) = lineValue G x s a := by
  have hv : translation T (s • unit) (T.op (-(s • unit)) x) = x := DFunLike.congr_fun (T.mul_neg _) x
  unfold lineValue
  rw [← S.tip_image, ← hv] at h ⊢
  have hg := h.pull (S.fixed _)
  have he := hg.unitary_value (translation T (s • unit)) (S.fixed _)
  rw [hv] at he ⊢
  exact ⟨hg, he.symm⟩

/-- The upper tip moved to the origin and reflected. -/
theorem upper_end (K : Kinematics G) (ha : 0 < a) (h : Regular G.vacuum x (G.net.alg (tip (s-a) a))) :
    UniqueCFT.Entropy.Sector.Admits G ((mirror G.base).act (T.op (-(s • unit)) x)) (vertical a) ∧
      reading G ((mirror G.base).act (T.op (-(s • unit)) x)) (vertical a) =
        lineValue G x (s-a) a := by
  let J := mirror G.base
  have hj : J.act G.vacuum = G.vacuum := mirror_vacuum
  have hv : translation T (s • unit) (T.op (-(s • unit)) x) = x := DFunLike.congr_fun (T.mul_neg _) x
  have hm : conjugate (translation T (s • unit)) (G.net.alg (tip (-a) a)) =
      G.net.alg (tip (s-a) a) := by
    rw [UniqueCFT.Modular.Table.translate_eq S.covariant, tip, image_image, tip]
    congr 2
    funext p
    rw [add_assoc, ← add_smul, neg_add_eq_sub]
  have hr : reflect ⁻¹' tip (-a) a = cone (vertical a) := by
    ext p
    have h₁ : time (reflect p) = -time p := by simp [time, reflect]; ring
    have h₂ : ‖position (reflect p)‖ = ‖position p‖ := by
      rw [show position (reflect p) = starRingEnd ℂ (position p) by
        apply Complex.ext <;> simp [position, reflect]; ring, Complex.norm_conj]
    rw [mem_preimage, mem_tip ha, mem_vertical ha, h₁, h₂]
    constructor <;> rintro ⟨h₃,h₄⟩ <;> constructor <;> linarith
  unfold lineValue
  rw [← hm, ← hv] at h ⊢
  have hg := h.pull (S.fixed _)
  have he := hg.unitary_value (translation T (s • unit)) (S.fixed _)
  have hq := hg.antiunitary J hj
  have hq' := hg.antiunitary_value J hj
  rw [K.mirror_image _ (tip_open _ _), hr] at hq hq'
  rw [hv] at he ⊢
  exact ⟨hq, hq'.trans he.symm⟩

end Space
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation
end
