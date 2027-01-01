module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Rapidity.Join
import Mathlib.Tactic.Linarith

/-! One holomorphic vector orbit provides all small tilted probes,
with the original real orbit strictly inside the common strip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Rapidity

open Critical Filter MeasureTheory Real Set
open Planar.Recovery.Plane (space)
open Scalar (Test)
open UniqueCFT.Modular
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H} {K : StandardSubspace H}
    {c Δ θ r a t : ℝ} {b : Test Q c}
    {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}

theorem strip (he : AngleReach j K ht) (b : Test Q c) :
    ∃ F : ℂ → H, (∀ t : ℝ, DifferentiableAt ℂ F t) ∧
      (∀ t : ℝ, F t = unitary K t (j b.wave)) ∧
        ∀ᶠ θ in 𝓝 (0:ℝ), ∃ h : b.Good θ, ∀ t : ℝ,
          F (t + θ*Complex.I) = unitary K t (j (b.turn ht h).wave) := by
  obtain ⟨r,hr,hp,hn,hq⟩ := two_sides b
  obtain ⟨F,hd,hc,hb,h₀,_⟩ := between he hn hq ⟨add_pos hr hr,hp⟩
  let G (z : ℂ) := F (z + r*Complex.I)
  have hm {θ : ℝ} (h : b.Good θ) (hv : θ ∈ Ioo (-r) r) (t : ℝ) :
      G (t + θ*Complex.I) = unitary K t (j (b.turn ht h).wave) := by
    have hs : 0 < θ+r := by linarith only [hv.1]
    have hw : θ+r < r+r := by linarith only [hv.2]
    have hu := Reach.value (U := fun v => (unitary K v).toLinearIsometry)
      hd hc hb h₀ (between he hn h ⟨hs,hw.trans hp⟩) hs hw.le t
    rw [Complex.ofReal_add,add_mul,← add_assoc] at hu
    exact hu
  have hi : (0:ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr,hr⟩
  refine ⟨G,fun t => ?_,fun t => ?_,?_⟩
  · have ho : IsOpen {z : ℂ | 0 < z.im ∧ z.im < r+r} :=
      isOpen_Ioo.preimage Complex.continuous_im
    refine (hd.differentiableAt (ho.mem_nhds ?_)).comp (t:ℂ)
      (show DifferentiableAt ℂ (fun z : ℂ => z + r*Complex.I) t from
        differentiableAt_id.add_const _)
    simpa using (show 0 < r ∧ r < r+r from ⟨hr,lt_add_of_pos_right r hr⟩)
  · have hu := hm b.good.self_of_nhds hi t
    rwa [Complex.ofReal_zero,zero_mul,add_zero,turn_zero] at hu
  filter_upwards [b.good,isOpen_Ioo.mem_nhds hi] with θ hθ hv
  exact ⟨hθ,hm hθ hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Rapidity
end
