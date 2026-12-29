module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Net
public import UniqueCFT.Entropy.Pulse.FrameMotion
public import UniqueCFT.Entropy.Pulse.Reflection
import Mathlib.Tactic.Ring

/-! The same local algebra and unitary actions in the length unit of the disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Scale

open Set Real Filter
open UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Pulse
open UniqueCFT.Entropy UniqueCFT.Entropy.Pulse PulseWord.Algebra
open scoped Pointwise Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N : Net H} {Ω : H} {s : ℝ}

theorem alg (N : Net H) (s : ℝ) (U : Set Point) :
    (units N s).alg U = N.alg (exp s • U) := rfl

theorem spacelike_iff (s : ℝ) (p q : Point) :
    spacelike (exp s • p) (exp s • q) ↔ spacelike p q := by
  simp only [spacelike,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,← mul_sub]
  rw [show exp s * (p.1-q.1) * (exp s * (p.2.2-q.2.2)) +
      (exp s * (p.2.1-q.2.1))^2 =
      (exp s)^2 * ((p.1-q.1) * (p.2.2-q.2.2) + (p.2.1-q.2.1)^2) by ring]
  exact mul_pos_iff_of_pos_left (sq_pos_of_pos (exp_pos _))

theorem local_net (h : Local N.alg) (s : ℝ) : Local (units N s).alg := by
  intro U V hu hv hd
  apply h _ _ (hu.smul₀ (exp_pos s).ne') (hv.smul₀ (exp_pos s).ne')
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
  exact (spacelike_iff s p q).mpr (hd p hp q hq)

theorem cyclic (h : ∀ U : Set Point, IsOpen U → U.Nonempty → Cyclic (N.alg U) Ω)
    (s : ℝ) : ∀ U : Set Point, IsOpen U → U.Nonempty → Cyclic ((units N s).alg U) Ω :=
  fun _ ho hn => h _ (ho.smul₀ (exp_pos s).ne') (hn.image _)

theorem map_image (s : ℝ) (U : Set Point) {f g : Point → Point}
    (he : ∀ p : Point, f (exp s • p) = exp s • g p) :
    f '' (exp s • U) = exp s • (g '' U) := by
  rw [← image_smul,← image_smul,image_image,image_image]
  simp only [he]

theorem reflected (s : ℝ) (U : Set Point) :
    reflect ⁻¹' (exp s • U) = exp s • (reflect ⁻¹' U) := by
  ext p
  rw [mem_preimage, mem_smul_set_iff_inv_smul_mem₀ (exp_pos s).ne',
    mem_smul_set_iff_inv_smul_mem₀ (exp_pos s).ne', mem_preimage]
  simp [reflect]

def mirror (h : Pulse.Reflection N Ω) (s : ℝ) : Pulse.Reflection (units N s) Ω where
  J := h.J
  fixes := h.fixes
  image U ho := by
    rw [alg, alg, h.image _ (ho.smul₀ (exp_pos s).ne')]
    apply congrArg N.alg
    apply map_image
    intro p
    simp [reflect]

def motion (h : RailMotion N Ω (exp s)) : RailMotion (units N s) Ω 1 where
  op := h.op
  fixes := h.fixes
  image U ho := by
    rw [alg, alg, h.image _ (ho.smul₀ (exp_pos s).ne')]
    apply congrArg N.alg
    apply map_image
    intro p
    simp [railFrame,mul_sub]

def translation (T : Translation H) (s : ℝ) : Translation H where
  op p := T.op (exp s • p)
  zero := by rw [smul_zero,T.zero]
  add a b := by rw [smul_add,T.add]
  iso _ := T.iso _
  strong ξ := by
    have h : Tendsto (fun p : Point => exp s • p) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_const_smul (exp s) : Continuous (fun p : Point => exp s • p)).tendsto 0
    simpa only [ContinuousAt, Function.comp_def, smul_zero] using (T.strong ξ).tendsto.comp h

theorem covariant {T : Translation H} (h : T.Covariant N.alg) (s : ℝ) :
    (translation T s).Covariant (units N s).alg := by
  intro p U B
  have hs : exp s • shifted p U = shifted (exp s • p) (exp s • U) := by
    ext q
    rw [mem_smul_set_iff_inv_smul_mem₀ (exp_pos s).ne']
    change (exp s)⁻¹ • q + p ∈ U ↔ q + exp s • p ∈ exp s • U
    rw [mem_smul_set_iff_inv_smul_mem₀ (exp_pos s).ne',smul_add,inv_smul_smul₀ (exp_pos s).ne']
  rw [alg,alg,hs,h,Translation.act,Translation.act]
  simp only [translation,smul_neg]

end Scale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
