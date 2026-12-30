module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Reading.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Form.Pair
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Shape.Turn

/-! The physical sphere rotations implement every planar rotation
on all bounded windows of one latitude. Both the state of the
measurement and the reference vacuum are fixed by that unitary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Reading

open Set Metric Real
open Physical (arc core hull north south first last)
open UniqueCFT.Geometry (angleWidth angleWidth_pos)

variable {n k l : ℕ} {s t a b κ : ℝ} {E F : Set ℂ} {f : Set ℂ → ℝ}

open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Modular.Inclusion (Ground)
open Corner (Rotations rotateSphere)
open Corner.Shape (reading_fixed)
open scoped Pointwise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {ξ : ℝ → H} {x Ω : H}
    {z : ℝ × ℝ} {T : ℝ}

def Stable (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) : Prop :=
  ∀ s : ℝ, ∃ U : Motion H, U x = x ∧ U Ω = Ω ∧ ∀ E : Set ℂ, IsOpen E →
    Bornology.IsBounded E → M E = conjugate U (M (roll s E))

theorem stable (hg : Rotations G ξ) (hz : z ∈ Loop.patch) (T : ℝ) :
    Stable (Table.net G z) (ξ T) G.vacuum := by
  intro s
  let p := Circle.exp (-s)
  let a := Circle.exp (Complex.arg p / 2)
  have ha : a*a = p := by unfold a; rw [← Circle.exp_add,add_halves,Circle.exp_arg]
  obtain ⟨U,hU,hx,hu⟩ := hg a 0 (by simp)
  have he : rotateSphere a 0 = rotation p := funext fun w => by
    rw [Corner.Shape.spin_zero,ha,rotation_apply]
  refine ⟨U,hx T,hU,fun E ho hb => ?_⟩
  let r := orbit z
  have hr : 0 < r := orbit_pos hz
  have hi : rotateSphere a 0 '' (r • (rotation p ⁻¹' E)) = r • E := by
    rw [he]
    have hh : r • (rotation p ⁻¹' E) = rotation p ⁻¹' (r • E) := by
      ext w
      rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne',mem_preimage,mem_preimage,
        mem_smul_set_iff_inv_smul_mem₀ hr.ne',map_smul]
    rw [hh,image_preimage_eq _ (rotation p).surjective]
  have ht := hu _ ((ho.preimage (rotation p).continuous).smul₀ hr.ne')
    (((rotation p).isometry.antilipschitzWith.isBounded_preimage hb).smul₀ r)
    (hi.symm ▸ hb.smul₀ r) (by simp)
  rw [hi] at ht
  exact ht.symm

theorem stable_info (hm : Seamless M) (hc : Crossed E F) (hx : ‖x‖ = 1)
    {U : Motion H} (he : U x = x) (hu : ∀ E, IsOpen E → Bornology.IsBounded E →
      M E = conjugate U (M (roll s E))) :
    info x M E F = info x M (roll s E) (roll s F) := by
  have h₁ := hu _ (hc.first.inter hc.last) (hc.first_bounded.subset inter_subset_left)
  have h₂ := hu _ (hc.last.sdiff isClosed_closure)
    (hc.last_bounded.subset (sdiff_subset (t := closure E)))
  rw [info_left hm hc,info_left hm (roll_crossed s hc),← roll_inter,← roll_difference,
    h₁,hu E hc.first hc.first_bounded,h₂]
  simpa only [he] using chargeAt_conjugate U hx (M (roll s (E ∩ F))) (M (roll s E))
    (M (roll s (F \ closure E)))

theorem Stable.corner (h : Stable M x Ω) (hm : Seamless M) (hc : Crossed E F)
    (hx : ‖x‖ = 1) (hΩ : ‖Ω‖ = 1) (s : ℝ) :
    Form.corner M E F x Ω = Form.corner M (roll s E) (roll s F) x Ω := by
  obtain ⟨U,he,hv,hu⟩ := h s
  have hr (A : Set ℂ) (ho : IsOpen A) (hb : Bornology.IsBounded A) :
      Corner.Mix.reading (M A) x Ω = Corner.Mix.reading (M (roll s A)) x Ω := by
    rw [hu A ho hb,reading_fixed U he hv]
  rw [Form.corner,Form.corner,Read.Mix.direction_unit hx,
    stable_info hm hc hx he hu,stable_info hm hc hΩ hv hu,
    hr E hc.first hc.first_bounded,hr F hc.last hc.last_bounded,
    hr _ (hc.first.inter hc.last) (hc.first_bounded.subset inter_subset_left),
    hr _ (hc.first.union hc.last) (hc.first_bounded.union hc.last_bounded),
    roll_inter,roll_union]

theorem Stable.joint (h : Stable M x Ω) (hc : Crossed E F)
    (hx : ‖x‖ = 1) (hΩ : ‖Ω‖ = 1) (s : ℝ) :
    Form.joint (M E) (M F) x Ω - mutualInfo Ω (M E) (M F) =
      Form.joint (M (roll s E)) (M (roll s F)) x Ω - mutualInfo Ω (M (roll s E)) (M (roll s F)) := by
  obtain ⟨U,he,hv,hu⟩ := h s
  rw [Form.joint,Form.joint,Read.Mix.value_unit hx,Read.Mix.value_unit hx,
    hu E hc.first hc.first_bounded,hu F hc.last hc.last_bounded,← conjugate_join,
    reading_fixed U he hv,reading_fixed U he hv,reading_fixed U he hv]
  have h₁ := mutualInfo_conjugate U hx (M (roll s E)) (M (roll s F))
  have h₂ := mutualInfo_conjugate U hΩ (M (roll s E)) (M (roll s F))
  rw [he] at h₁
  rw [hv] at h₂
  rw [h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Reading
