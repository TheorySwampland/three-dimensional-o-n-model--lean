module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Fit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null.Translate
public import UniqueCFT.Entropy.WordConjugation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Heated local vectors of a physical vacuum. The local algebra belongs to
a double cone centered at the origin. Translations, rotations and the wedge
reflection keep the class, with the same heat time and a larger double cone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation

open UniqueCFT.Diamond.Domain UniqueCFT.Geometry.Wedge UniqueCFT.Cap
open UniqueCFT.Geometry.Pulse (time position)
open UniqueCFT.Modular.Inclusion (Ground Kinematics mirror)
open UniqueCFT.Modular.Table (translation)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Complex Set Filter
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {T : Translation E} {R : ℝ → Motion E} {ρ τ : ℝ} {x : E}

/-- The open double cone of radius ρ centered at the origin. -/
def core (ρ : ℝ) : Set Point := {p | ‖position p‖ + |time p| < ρ}

theorem core_open (ρ : ℝ) : IsOpen (core ρ) := by
  have hc : Continuous fun p : Point => ‖position p‖ + |time p| := by fun_prop
  exact isOpen_lt hc continuous_const

theorem core_mono {σ : ℝ} (h : ρ ≤ σ) : core ρ ⊆ core σ := fun _ hp => hp.trans_le h

theorem core_nonempty (h : 0 < ρ) : (core ρ).Nonempty := by
  refine ⟨0, ?_⟩
  change ‖position 0‖ + |time 0| < ρ
  rw [show position 0 = 0 by apply Complex.ext <;> simp [position], show time 0 = 0 by simp [time]]
  simpa using h

theorem core_shift (ρ : ℝ) (q : Point) :
    (fun p => p + q) '' core ρ ⊆ core (ρ + (‖position q‖ + |time q|)) := by
  rintro _ ⟨p,hp,rfl⟩
  have ht : time (p+q) = time p + time q := by simp [time]; ring
  have hx : position (p+q) = position p + position q := by
    apply Complex.ext <;> simp [position]; ring
  change ‖position (p+q)‖ + |time (p+q)| < _
  rw [ht, hx]
  have hp' : ‖position p‖ + |time p| < ρ := hp
  linarith [norm_add_le (position p) (position q), abs_add_le (time p) (time q)]

theorem core_rotate (ρ θ : ℝ) : rotate θ '' core ρ = core ρ := by
  ext p
  obtain ⟨q,rfl⟩ := (rotate θ).surjective p
  rw [rotate_mem_image_iff]
  change _ ↔ ‖position (rotate θ q)‖ + |time (rotate θ q)| < ρ
  rw [rotate, UniqueCFT.GNS.Spectrum.SpatialRotation.time_turn,
    UniqueCFT.GNS.Spectrum.SpatialRotation.position_turn, LinearIsometryEquiv.norm_map]
  rfl

theorem core_reflect (ρ : ℝ) : reflect ⁻¹' core ρ = core ρ := by
  ext p
  change ‖position (reflect p)‖ + |time (reflect p)| < ρ ↔ _
  have ht : time (reflect p) = -time p := by simp [time, reflect]; ring
  have hx : position (reflect p) = starRingEnd ℂ (position p) := by
    apply Complex.ext <;> simp [position, reflect]; ring
  rw [ht, hx, abs_neg, Complex.norm_conj]
  rfl

/-- Coordinates of a point in the centered double cone. -/
theorem core_bound {p : Point} (hp : p ∈ core ρ) : |p.1| < ρ ∧ |p.2.1| < ρ ∧ |p.2.2| < ρ := by
  have h : ‖position p‖ + |time p| < ρ := hp
  have hi := (Complex.abs_im_le_norm (position p))
  have hr := (Complex.abs_re_le_norm (position p))
  have h₁ : p.1 = (position p).im - time p := by simp [position, time]; ring
  have h₂ : p.2.2 = (position p).im + time p := by simp [position, time]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [h₁]
    exact (abs_sub _ _).trans_lt ((add_le_add_left hi _).trans_lt h)
  · exact hr.trans_lt (lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg _)) h)
  · rw [h₂]
    exact (abs_add_le _ _).trans_lt ((add_le_add_left hi _).trans_lt h)

/-- Heated vectors of the centered double cone. -/
def Probe (S : Space G T R) (ρ τ : ℝ) (x : E) : Prop :=
  ∃ A ∈ G.net.alg (core ρ), x = S.heat.T τ (A G.vacuum)

namespace Space

variable (S : Space G T R)

include S

theorem heat_motion {V : Motion E} (hV : ∀ (s : ℝ) y, V (T.op (s • unit) y) = T.op (s • unit) (V y))
    (hτ : 0 ≤ τ) (y : E) : V (S.heat.T τ y) = S.heat.T τ (V y) := by
  let W : E →L[ℂ] E := V.toContinuousLinearEquiv.toContinuousLinearMap
  refine ((S.clock.upper y).map W (fun z => (V.norm_map z).le)).unique
    ((S.clock.upper (V y)).mono (V.norm_map y).le) (fun s => ?_)
      (show 0 ≤ (vertical τ).im by simpa using hτ)
  change V (S.clock.act s y) = S.clock.act s (V y)
  rw [S.clock_continues, along_apply, hV]
  rfl

theorem move {V : Motion E} (hv : V G.vacuum = G.vacuum)
    (hV : ∀ (s : ℝ) y, V (T.op (s • unit) y) = T.op (s • unit) (V y)) {σ : ℝ}
    (hi : conjugate V (G.net.alg (core ρ)) ≤ G.net.alg (core σ)) (hτ : 0 ≤ τ)
    (hx : Probe S ρ τ x) : Probe S σ τ (V x) := by
  obtain ⟨A,hA,rfl⟩ := hx
  have hs : V.symm G.vacuum = G.vacuum := by
    apply V.injective
    rw [V.apply_symm_apply, hv]
  refine ⟨V.conjStarAlgEquiv A, hi ?_, ?_⟩
  · rw [mem_conjugate, StarAlgEquiv.symm_apply_apply]
    exact hA
  · rw [S.heat_motion hV hτ]
    exact congrArg (fun y => S.heat.T τ (V (A y))) hs.symm

theorem probe_shift (hτ : 0 ≤ τ) (q : Point) (hx : Probe S ρ τ x) :
    Probe S (ρ + (‖position q‖ + |time q|)) τ (T.op q x) := by
  refine S.move (V := translation T q) (S.fixed q) (fun s y => ?_) ?_ hτ hx
  · change T.op q (T.op (s • unit) y) = T.op (s • unit) (T.op q y)
    have hc := T.add q (s • unit)
    rw [add_comm, T.add] at hc
    exact (DFunLike.congr_fun hc y).symm
  · rw [UniqueCFT.Modular.Table.translate_eq S.covariant]
    exact G.net.mono (core_shift ρ q)

omit S in
theorem rotate_unit (θ : ℝ) : rotate θ unit = unit := by
  simp only [rotate_apply, ofSpaceTime, unit]
  ext <;> simp

theorem probe_turn (hτ : 0 ≤ τ) (θ : ℝ) (hx : Probe S ρ τ x) :
    Probe S ρ τ ((R θ).symm x) := by
  have hv : (R θ).symm G.vacuum = G.vacuum := by
    apply (R θ).injective
    rw [(R θ).apply_symm_apply, (S.turn θ).vacuum]
  refine S.move (V := (R θ).symm) hv (fun s y => ?_) ?_ hτ hx
  · apply (R θ).injective
    rw [(R θ).apply_symm_apply, (S.turn θ).translate, (R θ).apply_symm_apply, rotate_smul,
      rotate_unit]
  · have hi := (S.turn θ).image _ (core_open ρ)
    rw [core_rotate] at hi
    exact (conjugate_le (u := (R θ)⁻¹)).mpr (by rw [inv_inv, hi])

omit [CompleteSpace E] S in
private theorem swap (J : Conjugation E) (y z : E) : ⟪J.act y, z⟫_ℂ = ⟪J.act z, y⟫_ℂ := by
  simpa only [J.twice] using J.inner_eq y (J.act z)

private theorem upper_bilinear (J : Conjugation E) (y z : E) :
    UpperBound (fun w => ⟪J.act y, S.clock.act w z⟫_ℂ) (‖y‖*‖z‖) where
  hol := (innerSL ℂ _).differentiable.comp_differentiableOn (S.clock.upper z).hol
  cont := (innerSL ℂ _).continuous.comp_continuousOn (S.clock.upper z).cont
  bound _ hw := (norm_inner_le_norm _ _).trans (mul_le_mul (J.act.norm_map _).le
    (S.clock.contract hw z) (norm_nonneg _) (norm_nonneg _))

/-- An antiunitary that reverses time commutes with the heat. -/
theorem heat_reverse (J : Conjugation E)
    (hJ : ∀ (s : ℝ) y, J.act (T.op (s • unit) y) = T.op (-(s • unit)) (J.act y))
    (hτ : 0 ≤ τ) (y : E) : J.act (S.heat.T τ y) = S.heat.T τ (J.act y) := by
  have hz : 0 ≤ (vertical τ).im := by simpa using hτ
  have hb (y z : E) : ⟪J.act y, S.clock.act (vertical τ) z⟫_ℂ =
      ⟪J.act z, S.clock.act (vertical τ) y⟫_ℂ := by
    refine (upper_bilinear S J y z).unique ((upper_bilinear S J z y).mono
      (mul_comm ‖z‖ ‖y‖).le) (fun s => ?_) hz
    rw [S.clock_continues, along_apply, along_apply, swap J y, hJ]
    have hi := (LinearIsometry.mk (T.op (s • unit)).toLinearMap
      (fun z => (T.iso (s • unit)).norm_map_of_map_zero (map_zero _) z)).inner_map_map
        (T.op (-(s • unit)) (J.act z)) y
    change ⟪T.op (s • unit) (T.op (-(s • unit)) (J.act z)), T.op (s • unit) y⟫_ℂ = _ at hi
    rw [show T.op (s • unit) (T.op (-(s • unit)) (J.act z)) = J.act z from
      DFunLike.congr_fun (T.mul_neg _) _] at hi
    exact hi.symm
  apply ext_inner_right ℂ
  intro z
  change ⟪J.act (S.clock.act (vertical τ) y), z⟫_ℂ = ⟪S.clock.act (vertical τ) (J.act y), z⟫_ℂ
  rw [swap J, ← S.clock_continues.symmetric hτ, hb]

omit S in
theorem mirror_vacuum : (mirror G.base).act G.vacuum = G.vacuum :=
  UniqueCFT.Modular.modularConjugation_vacuum G.base.1 G.base.2

/-- The wedge reflection reverses the two null translations. -/
theorem mirror_translate (p : Point) (y : E) :
    (mirror G.base).act (T.op p y) = T.op (reflect p) ((mirror G.base).act y) :=
  (MagneticNet.Null.translate S.covariant S.fixed S.spectrum).2 p y

theorem probe_mirror (K : Kinematics G) (hτ : 0 ≤ τ) (hx : Probe S ρ τ x) :
    Probe S ρ τ ((mirror G.base).act x) := by
  obtain ⟨A,hA,rfl⟩ := hx
  let J := mirror G.base
  have hm := J.push_mem_image hA
  rw [K.mirror_image _ (core_open ρ), core_reflect] at hm
  refine ⟨J.push A, hm, ?_⟩
  rw [S.heat_reverse (mirror G.base) (fun s y => ?_) hτ, J.push_apply,
    show J.act G.vacuum = G.vacuum from mirror_vacuum]
  rw [S.mirror_translate]
  congr 1
  simp [reflect, unit]

end Space
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation
end
