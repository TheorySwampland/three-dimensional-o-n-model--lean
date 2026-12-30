module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Chord.Other
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Chord.Rigid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Chord.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Move the tangent at either endpoint to the horizontal. The
coefficient of the resulting quadratic is linear in the original
curvature. This transfers the almost everywhere duality of the
annular sector to both tips simultaneously. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Chord

open Set Real Metric
open Loop.Time
open UniqueCFT.Entropy.Sweep (PlanarMap)
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)

variable {p u a R t : ℝ} {z : ℂ}

def twist (p u a : ℝ) : ℂ :=
  ⟨root p u/(4-p^2),4*(a*p)*u/(4-p^2)⟩

def turn (p u a : ℝ) (z : ℂ) := twist p u a * (z - endpoint p a)

theorem twist_unit (hp : p ∈ small) (hu : u ∈ angles) (ha : |a| = 1) :
    ‖twist p u a‖ = 1 := by
  have he : a^2 = 1 := by rw [← sq_abs,ha,one_pow]
  have hh := base_pos hp
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply,one_pow]
  change (root p u/(4-p^2)) * (root p u/(4-p^2)) +
    (4*(a*p)*u/(4-p^2)) * (4*(a*p)*u/(4-p^2)) = 1
  field_simp
  linarith only [root_sq hp hu,congrArg (fun x => x * p^2 * u^2) he]

theorem turn_norm (hp : p ∈ small) (hu : u ∈ angles) (ha : |a| = 1) (z : ℂ) :
    ‖turn p u a z‖ = dist z (endpoint p a) := by
  rw [turn,norm_mul,twist_unit hp hu ha,one_mul,dist_eq_norm]

theorem trace_turn (hp : p ∈ small) (hu : u ∈ angles) (ha : |a| = 1) (z : ℂ) :
    trace p u (turn p u a z) = -(root p u) * value p u z := by
  have he : a^2 = 1 := by rw [← sq_abs,ha,one_pow]
  have hh := base_pos hp
  have hr := root_pos hp hu
  have h₁ : -(root p u) * value p u z =
      root p u*z.im + 2*u*(‖z‖^2-p^2) := by
    rw [value,slope]
    field_simp
    ring
  have h₂ : (4-p^2)*(turn p u a z).im =
      root p u*z.im + 4*(a*p)*u*(z.re-a*p) := by
    simp only [turn,Complex.mul_im,twist,endpoint,Complex.sub_im,Complex.sub_re,
      Complex.ofReal_im,Complex.ofReal_re,sub_zero]
    field_simp
  rw [trace,turn_norm hp hu ha,h₁,h₂]
  simp only [endpoint,dist_eq_norm,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
    Complex.sub_im,Complex.sub_re,Complex.ofReal_im,Complex.ofReal_re,sub_zero]
  linarith only [congrArg (fun x => x*p^2*u) he]

theorem small_end (hp : p ∈ small) (ha : |a| = 1) (hR : R ≤ p/8) :
    ball (endpoint p a) R ⊆ domain p := by
  intro z hz
  have hh := norm_le_norm_sub_add z (endpoint p a)
  rw [mem_ball,dist_eq_norm] at hz
  rw [endpoint_norm hp ha] at hh
  exact mem_ball_zero_iff.mpr (by linarith only [hp.1,hR,hz,hh])

theorem model_preimage (hp : p ∈ small) (hu : u ∈ angles) (ha : |a| = 1)
    (hR : R ≤ p/8) (ht : 0 < t) :
    turn p u a ⁻¹' model p u R t =
      (cap p u ∩ ball (endpoint p a) R) \ closure (ball (endpoint p a) t) := by
  ext z
  have he : trace p u (turn p u a z) < 0 ↔ 0 < value p u z := by
    rw [trace_turn hp hu ha,neg_mul,neg_lt_zero,mul_pos_iff_of_pos_left (root_pos hp hu)]
  rw [mem_preimage,model,mem_ofPred_eq,he,turn_norm hp hu ha,mem_sdiff,mem_inter_iff,
    closure_ball _ ht.ne',mem_closedBall,not_le]
  constructor
  · rintro ⟨hz,hh,hv⟩
    have h : z ∈ ball (endpoint p a) R := mem_ball.mpr hz
    exact ⟨⟨⟨small_end hp ha hR h,hv⟩,h⟩,hh⟩
  rintro ⟨⟨hz,h⟩,ht⟩
  exact ⟨mem_ball.mp h,ht,hz.2⟩

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {τ : ℕ → ℝ} {V : Filter Light.Index}

local notation "𝓜" => planeNet G.net

theorem endpoint_dual (q : Lower.Source G τ V)
    (hp : p ∈ small) (hu : u ∈ angles) (ha : |a| = 1) (hR : R ≤ p/8) (ht : 0 < t)
    (hm : DualAt 𝓜 (model p u R t)) :
    DualAt 𝓜 ((cap p u ∩ ball (endpoint p a) R) \ closure (ball (endpoint p a) t)) := by
  let c : Circle := ⟨twist p u a,mem_sphere_zero_iff_norm.mpr (twist_unit hp hu ha)⟩
  have he := q.rigid c (twist p u a * endpoint p a)
  have hi : PlanarMap G.vacuum 𝓜 𝓜 (turn p u a) := by
    have hh : turn p u a = (fun z => rotation c z - (twist p u a * endpoint p a)) := by
      funext z
      rw [turn,mul_sub,rotation_apply]
    rw [hh]
    exact he
  have hc : Continuous (turn p u a) := continuous_const.mul (continuous_id.sub continuous_const)
  rw [← model_preimage hp hu ha hR ht]
  exact dual_preimage q.planar hi hc (model_open _ _ _ _) (model_bounded _ _ _ _) hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Chord
end
