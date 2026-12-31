module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Fold.Causal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Turn.Result
public import UniqueCFT.Geometry.Pulse.RailCover
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Composition of causal propagation along one rapidity axis and at the two spatial ends. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost

open Set Real Metric
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (plane shadow develop above below)

variable {a c h r u t s w : ℝ} {x y z : ℂ}

open Loop.Time hiding plane
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion (Ground)
open Corner.Thin (Advance)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {X : H} {V U : Motion H} {A B : Set ℂ}
    {τ : ℕ → ℝ} {ℱ : Filter Light.Index}

local notation "𝓜" => planeNet G.net

open UniqueCFT.Cap (rotate)
open UniqueCFT.Geometry.Pulse (mem_shadow isOpen_develop continuous_plane spacelike_of_shadow
  plane_develop time position)
open UniqueCFT.Modular.Inclusion (Kinematics)
open UniqueCFT.Modular.Inclusion (boostAt)
open UniqueCFT.Entropy.Pulse (planeNet_open)

theorem Carries.comp {f g : Point → Point} (pu : Carries G U f) (pv : Carries G V g)
    (hf : Continuous f)
    (h : ∀ x y : ℂ, y ∈ shadow (g (plane x)) →
      shadow (f (plane y)) ⊆ shadow (f (g (plane x)))) :
    Carries G (U*V) (f ∘ g) := by
  intro A B ha hb hs
  have ho : IsOpen (plane ⁻¹' (f ⁻¹' develop B)) :=
    ((isOpen_develop hb).preimage hf).preimage continuous_plane
  rw [conjugate_mul]
  exact (conjugate_mono U (pv ha ho (fun z hz _ hy => (h z _ hy).trans (hs z hz)))).trans
    (pu ho hb fun _ hy => hy)

theorem Carries.advance (pu : Carries G U (boost r)) (pv : Carries G V (boost s))
    (hr : 1 ≤ r) (hs : 1 ≤ s) : Carries G (U*V) (boost (r*s)) := by
  have he : boost (r*s) = boost r ∘ boost s := funext fun p => (boost_mul _ _ p).symm
  rw [he]
  intro A B
  exact pu.comp pv (continuous_boost r) (fun _ _ hy _ hz => by
    rw [boost_mul]
    exact nested_shadow hr hs hy hz)

theorem Carries.reverse (pu : Carries G U (boost r)) : Carries G U (boost r⁻¹) := by
  intro A B ha hb h
  apply pu ha hb
  intro x hx
  change shadow _ ⊆ B
  rw [← reverse_shadow]
  exact h _ hx

theorem Carries.vacuum (K : Kinematics G) (hr : 0 < r) :
    Carries G (boostAt G.vacuum (G.net.cut 0) r) (boost r) := by
  intro A B ha hb h
  rw [planeNet_open _ ha,planeNet_open _ hb,K.boost_image _ hr _ (isOpen_develop ha)]
  apply G.net.mono
  rintro _ ⟨p,hp,rfl⟩ z hz
  by_contra hn
  have he (p q : Point) : spacelike (boost r p) q ↔ spacelike p (boost r⁻¹ q) := by
    simp only [spacelike,boost,div_inv_eq_mul,inv_mul_eq_div]
    have eq : (p.1/r-q.1)*(r*p.2.2-q.2.2) = (p.1-q.1*r)*(p.2.2-q.2.2/r) := by field_simp
    rw [eq]
  refine (mem_shadow.mp hz) ((he _ _).mpr (spacelike_of_shadow hp ?_))
  exact fun x hx => (he _ _).mp (by_contra fun hu => hn (h x hx (mem_shadow.mpr hu)))

theorem shadow_turn (t : ℝ) (p : Point) :
    shadow (rotate t p) = rotation (Circle.exp (-t)) '' shadow p := by
  rw [rotate,shadow,shadow,UniqueCFT.GNS.Spectrum.SpatialRotation.position_turn,
    UniqueCFT.GNS.Spectrum.SpatialRotation.time_turn]
  exact ((rotation _).toIsometryEquiv.image_closedBall _ _).symm

theorem plane_turn (t : ℝ) (x : ℂ) :
    rotate t (plane x) = plane (rotation (Circle.exp (-t)) x) := by
  have hh : ∀ p : Point, time p = 0 → p = plane (position p) := by
    rintro ⟨x,a,b⟩ hp
    simp only [time] at hp
    simp only [plane,position,Prod.mk.injEq]
    exact ⟨by linarith only [hp],trivial,by linarith only [hp]⟩
  rw [rotate,hh (UniqueCFT.GNS.Spectrum.SpatialRotation.turn (Circle.exp (-t)) (plane x)) (by rw [UniqueCFT.GNS.Spectrum.SpatialRotation.time_turn]; simp),
    UniqueCFT.GNS.Spectrum.SpatialRotation.position_turn]
  simp

theorem Carries.roll {f : Point → Point} (pu : Carries G U f) (pv : Carries G V (rotate t))
    (hf : Continuous f) : Carries G (U*V) (f ∘ rotate t) := by
  refine pu.comp pv hf ?_
  intro x y h
  rw [plane_turn] at h ⊢
  have he : y = rotation (Circle.exp (-t)) x := by simpa [shadow] using h
  rw [he]

theorem Carries.turn {f : Point → Point} (pu : Carries G U (rotate t)) (pv : Carries G V f) :
    Carries G (U*V) (rotate t ∘ f) := by
  refine pu.comp pv (rotate t).continuous ?_
  intro x y h
  rw [shadow_turn,shadow_turn]
  exact image_mono (by simpa [shadow] using h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost
end
