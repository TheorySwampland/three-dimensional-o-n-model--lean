module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Wedge
public import UniqueCFT.Conformal.Cap.Gap
public import UniqueCFT.Conformal.Cap.Geometry
public import UniqueCFT.Geometry.Sector.Tilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The directional charge of a heated local vector. Truncating a wedge of
diameter t to the double-null cap at its lower tip lowers the modular reading
by a nonnegative charge over t. The charge depends only on the time of the
moving tip and on the direction, and it is the same for both time directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation

open UniqueCFT.Diamond.Domain UniqueCFT.Geometry.Wedge UniqueCFT.Cap
open UniqueCFT.Geometry.Pulse (time position)
open UniqueCFT.Geometry.Sector UniqueCFT.Entropy.Sector
open UniqueCFT.Geometry.Cone (tilted vertical)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Modular.Table (translation)
open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {T : Translation E} {R : ℝ → Motion E} {ρ τ t a s θ : ℝ} {x : E}
    {O : Set Point}

/-- Rotate a region and move its origin to time t. -/
def domain (t θ : ℝ) (O : Set Point) := shifted (t,0,-t) (rotate θ '' O)

private theorem domain_eq (t θ : ℝ) (O : Set Point) :
    domain t θ O = rotate θ '' shifted (t,0,-t) O := by
  ext p
  obtain ⟨q,rfl⟩ := (rotate θ).surjective p
  rw [domain, rotate_mem_image_iff]
  change rotate θ q + (t,0,-t) ∈ rotate θ '' O ↔ _
  rw [← rotate_time_shift, rotate_mem_image_iff]
  rfl

theorem domain_reflect (t θ : ℝ) (O : Set Point) :
    domain (-t) θ (reflect ⁻¹' O) = reflect ⁻¹' domain t (-θ) O := by
  ext p
  obtain ⟨q,rfl⟩ := (rotate θ).surjective p
  rw [domain_eq, domain_eq, mem_preimage, reflect_rotate, rotate_mem_image_iff, rotate_mem_image_iff]
  simp only [shifted, mem_ofPred_eq, mem_preimage, reflect, Prod.fst_add, Prod.snd_add,
    neg_add, neg_neg]
  rfl

theorem flat_domain (t θ : ℝ) : domain t θ (region (const (-t))) = wedge t 0 θ := by
  rw [domain_eq, ← wedge_rotate, region_const, wedge_zero]
  apply congrArg (Set.image (rotate θ))
  ext p
  simp only [shifted, mem_ofPred_eq, Prod.fst_add, Prod.snd_add]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem curved_domain (ht : 0 < t) (θ : ℝ) :
    domain t θ (region (const (-t) + quad t⁻¹)) = cone (tilted 0 t θ) := by
  rw [domain_eq, cut_zero ht, cap_rotate, tilted_zero ht]

/-- The vector seen from a frame at time t with spatial direction θ. -/
def framed (T : Translation E) (R : ℝ → Motion E) (t θ : ℝ) (x : E) : E :=
  (R θ).symm (T.op (-(t • unit)) x)

namespace Space

variable (S : Space G T R) (K : Kinematics G)

include S

omit S in
theorem standard_region (hO : IsOpen O) (hn : O.Nonempty) (h : ∀ p ∈ O, -s < p.1 ∧ a < p.2.2) :
    StandardAt (G.net.alg O) G.vacuum := by
  let W : Set Point := {p | p.1 < -s ∧ p.2.2 < a}
  have hW : IsOpen W := by
    have h₁ : Continuous fun p : Point => p.1 := by fun_prop
    have h₂ : Continuous fun p : Point => p.2.2 := by fun_prop
    exact (isOpen_lt h₁ continuous_const).inter (isOpen_lt h₂ continuous_const)
  have hl : G.net.alg W ≤ (G.net.alg O).commutant := by
    refine G.locality O W hO hW fun p hp r hr => ?_
    obtain ⟨h₁,h₂⟩ := h p hp
    exact add_pos_of_pos_of_nonneg (mul_pos (by linarith [hr.1]) (by linarith [hr.2])) (sq_nonneg _)
  refine ⟨G.cyclic O hO hn, fun y => ?_⟩
  refine closure_mono ?_ (G.cyclic W hW ⟨(-s-1,0,a-1), ⟨by simp, by simp⟩⟩ y)
  rintro _ ⟨A,rfl⟩
  exact ⟨⟨A.val, hl A.property⟩, rfl⟩

omit S in
private theorem vertical_wedge (ha : 0 < a) (p : Point) (hp : p ∈ cone (vertical a)) :
    -a < p.1 ∧ 0 < p.2.2 := by
  rw [mem_vertical ha] at hp
  have hi := abs_le.mp (Complex.abs_im_le_norm (position p))
  have h₁ : p.1 = (position p).im - time p := by simp [position, time]; ring
  have h₂ : p.2.2 = (position p).im + time p := by simp [position, time]; ring
  constructor <;> linarith [hi.1, hp.1, hp.2]

omit S in
theorem vertical_nonempty (ha : 0 < a) : (cone (vertical a)).Nonempty := by
  refine ⟨(a/2) • unit, (mem_vertical ha _).mpr ?_⟩
  have h₁ : position ((a/2) • unit) = 0 := by apply Complex.ext <;> simp [position, unit]
  have h₂ : time ((a/2) • unit) = a/2 := by simp [time, unit]
  rw [h₁, h₂, norm_zero]
  constructor <;> linarith

/-- Double cones longer than the localization region read heated vectors. -/
theorem probe_vertical (hτ : τ ∈ Ioc (0:ℝ) 1) (hx : Probe S ρ τ x) (hr : 2*ρ < a) (ha : 0 < a) :
    UniqueCFT.Entropy.Sector.Admits G x (vertical a) := by
  refine S.probe_regular hτ hx ?_ (S.fits_dual (isOpen_cone _) (vertical_wedge ha))
    (standard_region (isOpen_cone _) (vertical_nonempty ha) (vertical_wedge ha))
  refine ⟨(a/2) • unit, ?_⟩
  have hc : Continuous fun q : Point => ‖position q‖ + |time q - a/2| := by fun_prop
  have h₀ : ‖position ((a/2) • unit)‖ + |time ((a/2) • unit) - a/2| < a/2 - ρ := by
    have h₁ : position ((a/2) • unit) = 0 := by apply Complex.ext <;> simp [position, unit]
    have h₂ : time ((a/2) • unit) = a/2 := by simp [time, unit]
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
  rw [mem_vertical ha, h₁, h₂]
  have hn := norm_add_le (position p) (position q)
  have h₃ := abs_le.mp (le_refl |time p|)
  have h₄ := abs_le.mp (le_refl |time q - a/2|)
  constructor <;> linarith [h₃.1, h₃.2, h₄.1, h₄.2]

/-- The frame moves regions at the origin to the given tip. -/
private theorem frame_image (t θ : ℝ) (hO : IsOpen O) :
    conjugate (translation T (t • unit) * R θ) (G.net.alg O) = G.net.alg (domain t θ O) := by
  rw [conjugate_mul, (S.turn θ).image O hO, UniqueCFT.Modular.Table.translate_eq S.covariant]
  congr 1
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    change q + t • unit + (t,0,-t) ∈ rotate θ '' O
    convert hq using 1
    ext <;> simp [unit]
  · intro hp
    exact ⟨p + (t,0,-t), hp, by ext <;> simp [unit]⟩

omit [CompleteSpace E] S in
private theorem frame_framed (t θ : ℝ) (x : E) :
    (translation T (t • unit) * R θ) (framed T R t θ x) = x := by
  change T.op (t • unit) (R θ ((R θ).symm (T.op (-(t • unit)) x))) = x
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact DFunLike.congr_fun (T.mul_neg _) x

private theorem frame_vacuum (t θ : ℝ) :
    (translation T (t • unit) * R θ) G.vacuum = G.vacuum := by
  change T.op (t • unit) (R θ G.vacuum) = _
  rw [(S.turn θ).vacuum, S.fixed]

private theorem forward_frame (hO : IsOpen O)
    (h : Regular G.vacuum x (G.net.alg (domain t θ O))) :
    Regular G.vacuum (framed T R t θ x) (G.net.alg O) ∧
      value G.vacuum x (G.net.alg (domain t θ O)) =
        value G.vacuum (framed T R t θ x) (G.net.alg O) := by
  rw [← S.frame_image t θ hO, ← frame_framed t θ x] at h
  have hg := h.pull (S.frame_vacuum t θ)
  have he := hg.unitary_value _ (S.frame_vacuum t θ)
  rw [frame_framed, S.frame_image t θ hO] at he
  exact ⟨hg, he⟩

/-- Truncation at the lower tip costs the charge of the frame at the upper tip. -/
theorem forward_gap (ht : 0 < t) (hw : Regular G.vacuum x (G.net.alg (wedge t 0 θ)))
    (hc : UniqueCFT.Entropy.Sector.Admits G x (tilted 0 t θ)) :
    t * (value G.vacuum x (G.net.alg (wedge t 0 θ)) - reading G x (tilted 0 t θ)) =
      capCharge K (framed T R t θ x) := by
  rw [← flat_domain] at hw ⊢
  unfold UniqueCFT.Entropy.Sector.Admits reading at *
  rw [← curved_domain ht] at hc ⊢
  obtain ⟨h₁,e₁⟩ := S.forward_frame (isOpen_region _) hw
  obtain ⟨h₂,e₂⟩ := S.forward_frame (isOpen_region _) hc
  rw [e₁, e₂]
  exact cap_charge_eq K (-t) ht h₁ h₂

/-- The same charge appears for the reflected vector with the reversed direction. -/
theorem reverse_gap (ht : 0 < t)
    (hw : Regular G.vacuum ((mirror G.base).act x) (G.net.alg (wedge t 0 (-θ))))
    (hc : UniqueCFT.Entropy.Sector.Admits G ((mirror G.base).act x) (tilted 0 t (-θ))) :
    t * (value G.vacuum ((mirror G.base).act x) (G.net.alg (wedge t 0 (-θ))) -
      reading G ((mirror G.base).act x) (tilted 0 t (-θ))) = capCharge K (framed T R (-t) θ x) := by
  let J := mirror G.base
  have hj : J.act G.vacuum = G.vacuum := mirror_vacuum
  have hopen (t θ : ℝ) {O : Set Point} (hO : IsOpen O) : IsOpen (domain t θ O) := by
    have h₁ := (rotate θ).isOpenMap O hO
    exact h₁.preimage (by fun_prop : Continuous fun p : Point => p + (t,0,-t))
  have hread {O : Set Point} (hO : IsOpen O)
      (h : Regular G.vacuum (J.act x) (G.net.alg (domain t (-θ) O))) :
      Regular G.vacuum (framed T R (-t) θ x) (G.net.alg (reflect ⁻¹' O)) ∧
        value G.vacuum (J.act x) (G.net.alg (domain t (-θ) O)) =
          value G.vacuum (framed T R (-t) θ x) (G.net.alg (reflect ⁻¹' O)) := by
    have hm := h.antiunitary J hj
    have he := h.antiunitary_value J hj
    rw [J.twice, K.mirror_image _ (hopen _ _ hO), ← domain_reflect] at hm he
    have hr : IsOpen (reflect ⁻¹' O) := hO.preimage (by unfold reflect; fun_prop)
    obtain ⟨hg,hg'⟩ := S.forward_frame hr hm
    exact ⟨hg, he.symm.trans hg'⟩
  rw [← flat_domain] at hw ⊢
  unfold UniqueCFT.Entropy.Sector.Admits reading at *
  rw [← curved_domain ht] at hc ⊢
  obtain ⟨h₁,e₁⟩ := hread (isOpen_region _) hw
  obtain ⟨h₂,e₂⟩ := hread (isOpen_region _) hc
  rw [e₁, e₂]
  exact reflected_cap_charge_eq K (-t) ht h₁ h₂

end Space
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation
end
