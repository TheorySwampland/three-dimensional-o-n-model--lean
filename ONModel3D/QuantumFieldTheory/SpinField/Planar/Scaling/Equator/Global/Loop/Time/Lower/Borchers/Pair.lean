module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Borchers.Nested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Borchers.Independent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Borchers.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Borchers.RightBlock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Split.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Split.Exchange

/-! A positive time flow with simple vacuum forces the two separated representations to agree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Splitting

open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain.Support

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {A B A' B' : VonNeumannAlgebra H}

open UniqueCFT.Geometry.Wedge (Flow Motion)
open UniqueCFT.Diamond.Domain (TubeAxis)
open Borchers

variable {V : Flow (Motion H)} {D : TubeAxis H} {δ : ℝ}
    (ha : ∀ (t : ℝ) (x : H), D.act t x = V t x)
    (hv : ∀ s, V s Ω = Ω)
    (hu : ∀ x : H, (∀ t : ℝ, V t x = x) → x = inner ℂ Ω x • Ω)
    (hΩ : ‖Ω‖ = 1)
    (h : Apart A B) (h' : Apart A' B')
    (hδ : 0 < δ)
    (ht : ∀ t : ℝ, |t| < 2*δ →
      (∀ a ∈ A, translate V t a ∈ A') ∧ (∀ b ∈ B, translate V t b ∈ B'))

include ha hv hu hΩ hδ ht in
theorem joint_support (hinc : coupled h ≤ coupled h')
    (hd : Cyclic (join A' B').commutant Ω)
    (hc : Cyclic (coupled h').commutant (right (pair Ω Ω))) :
    Cyclic (coupled h).commutant (left Ω) := by
  let P := projection (coupled h') (left Ω)
  let Z := 1 - projection (coupled h) (left Ω)
  have hP : P ∈ coupled h' := projection_mem _ _
  have hZ : Z ∈ coupled h := sub_mem (one_mem _) (projection_mem _ _)
  have hp : IsStarProjection P := isStarProjection_starProjection
  have hz : IsStarProjection Z := IsStarProjection.one_sub isStarProjection_starProjection
  have horth : rightBlock P * rightBlock Z = 0 := by
    rw [← rightBlock_mul hP (hinc hZ),show P * Z = 0 from projection_cut hinc _]
    exact ContinuousLinearMap.ext fun x => by rw [rightBlock_apply,zero_apply,map_zero,zero_apply]
  have hn : rightBlock P (pair Ω Ω) ≠ 0 := by
    have hne : Ω ≠ 0 := norm_ne_zero_iff.mp (hΩ ▸ one_ne_zero)
    have hl : left Ω ≠ 0 := fun he => hne (by rw [← left_out Ω,he,map_zero])
    intro he
    apply projection_nonzero hc hl
    change P (right (pair Ω Ω)) = 0
    rw [← right_rightBlock hP,he,map_zero]
  have hv' (t : ℝ) : productFlow V t (pair Ω Ω) = pair Ω Ω := by
    rw [productFlow_pair,hv]
  have hu' (v : Product H) (he : ∀ t : ℝ, productFlow V t v = v) :
      v = inner ℂ (pair Ω Ω) v • pair Ω Ω :=
    product_fixed D V ha hu (fun t => (productFlow_real ha t v).trans (he t))
  have hΩ' : ‖pair Ω Ω‖ = 1 := by rw [norm_pair,hΩ,one_mul]
  have hc' (t : ℝ) (hm : |t| < 2*δ) :
      Commute (rightBlock P) (translate (productFlow V) t (rightBlock Z)) :=
    rightBlock_translate_commute V t hZ (central_live h' hd) (ht t hm).1 (ht t hm).2
  have he := independent (productFlow_real ha) hv' hu' hδ hΩ'
    (rightBlock_projection hP hp) (rightBlock_projection hZ hz) hc' horth hn
  apply cyclic_of_projection
  apply separated_zero hc (hinc hZ)
  rw [← right_rightBlock hZ,he,map_zero]

include ha hv hu hΩ hδ ht h h' in
theorem intertwine_of_finite (hi : FiniteInfo Ω A' B')
    (hd : Cyclic (join A' B').commutant Ω)
    (hA : Cyclic A Ω) (hB : Cyclic B Ω) :
    ∃ e : H ≃ₗᵢ[ℂ] Product H, ∀ a ∈ A, ∀ b ∈ B, ∀ x, e (a (b x)) = rep a b (e x) := by
  obtain ⟨ha₀,hb₀⟩ := ht 0 (by rw [abs_zero]; exact mul_pos two_pos hδ)
  have hinc := coupled_le h h' (fun a hm => by simpa only [Borchers.translate_zero] using ha₀ a hm)
    (fun b hm => by simpa only [Borchers.translate_zero] using hb₀ b hm)
  have hc := cyclic_copy h' hΩ hi hd
  have hl := joint_support ha hv hu hΩ h h' hδ ht hinc hd hc
  obtain ⟨T,hT,h₁,h₂⟩ := exchange (live_mem h) (copy_mem h) live_proj copy_proj live_copy
    (u := left Ω) (v := right (pair Ω Ω)) rfl rfl hl (hc.mono (anti hinc))
    (fun x => joint_live h hA x.fst) (fun x => joint_copy h hA hB x.snd)
  exact intertwine h hT h₁ h₂

end Splitting

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
