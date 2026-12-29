module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Embedding.Unique
public import UniqueCFT.Field.Spectrum.Gram
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Ring

/-! The positive-depth points span the joint spectral Hilbert space.
Damping once makes an orthogonal vector an integrable density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Embedding

open MeasureTheory Filter Set QFTInfra.Foundation
open Critical.Rotation (EnergyPoint)
open NonGaussian.Harmonic.Spectrum (Law kernel_norm energy place)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (packetEnergyFourierKernel)
open UniqueCFT.GNS.Spectrum.Wick (Total)
open scoped ComplexConjugate InnerProductSpace

abbrev Site := Ioi (0 : ℝ) × Critical.Rotation.Plane

variable {σ : Measure EnergyPoint} {G : Point 2 → ℝ} (h : Law G σ)

include h in
theorem packet_mem (z : Site) : MemLp (packetEnergyFourierKernel z.1 z.2) 2 σ := by
  have hc : Continuous (packetEnergyFourierKernel z.1 z.2) := by
    unfold packetEnergyFourierKernel
    fun_prop
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  refine (h.integrable (mul_pos two_pos z.1.property)).congr ?_
  filter_upwards with q
  rw [kernel_norm, sq, ← Real.exp_add]
  congr 1
  ring

def packet (z : Site) : Lp ℂ 2 σ := (packet_mem h z).toLp _

theorem packet_apply (z : Site) :
    ⇑(packet h z) =ᵐ[σ] packetEnergyFourierKernel z.1 z.2 :=
  (packet_mem h z).coeFn_toLp

theorem packet_mul (s t : ℝ) (x y : Critical.Rotation.Plane) (q : EnergyPoint) :
    packetEnergyFourierKernel s x q * packetEnergyFourierKernel t y q =
      packetEnergyFourierKernel (s+t) (x+y) q := by
  rw [packetEnergyFourierKernel, packetEnergyFourierKernel, packetEnergyFourierKernel,
    ← Complex.exp_add, inner_add_right]
  congr 1
  push_cast
  ring

theorem packet_inner (z w : Site) :
    ⟪packet h z, packet h w⟫_ℂ = ↑(G (place (w.1.val + z.1.val) (w.2 - z.2))) := by
  rw [L2.inner_def, ← h.represent _ (add_pos w.1.property z.1.property)]
  apply integral_congr_ae
  filter_upwards [packet_apply h z, packet_apply h w] with q hz hw
  rw [hz, hw, RCLike.inner_apply, packet_conj, packet_mul, sub_eq_add_neg]

theorem packet_total : Total (packet h) := by
  have := h.locallyFinite
  let V := Submodule.span ℂ (range (packet h))
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  apply Submodule.orthogonal_eq_bot_iff.mp
  refine eq_bot_iff.mpr fun x hx => ?_
  rw [Submodule.mem_bot]
  have hz (z : Site) : ⟪x, packet h z⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal' _ _).mp hx _ (V.le_topologicalClosure
      (Submodule.subset_span ⟨z,rfl⟩))
  let f := fun q => packetEnergyFourierKernel 1 0 q * conj (x q)
  have hi : Integrable f σ := by
    let z : Site := (⟨1,one_pos⟩,0)
    refine (L2.integrable_inner (𝕜 := ℂ) x (packet h z)).congr ?_
    filter_upwards [packet_apply h z] with q hq
    rw [hq, RCLike.inner_apply]
  have he : f =ᵐ[σ] 0 := by
    apply packet_unique (energy h.cone) hi
    intro t ht y
    let z : Site := (⟨t+1, add_pos_of_nonneg_of_pos ht one_pos⟩,y)
    refine Eq.trans ?_ (hz z)
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [packet_apply h z] with q hq
    rw [hq, RCLike.inner_apply]
    dsimp only [f, z]
    rw [← mul_assoc, packet_mul, add_zero]
  apply Lp.ext
  filter_upwards [he, Lp.coeFn_zero ℂ 2 σ] with q hq hzero
  rw [hzero]
  exact (map_eq_zero_iff _ (starRingEnd ℂ).injective).mp
    ((mul_eq_zero.mp hq).resolve_left (Complex.exp_ne_zero _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Embedding
end
