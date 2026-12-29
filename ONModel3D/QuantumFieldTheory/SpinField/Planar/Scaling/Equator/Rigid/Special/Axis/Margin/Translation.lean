module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Embedding.Reflection
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Tactic.Abel

/-! Joint spectral multiplication implements the reflection-space translations. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Critical MeasureTheory Filter QFTInfra.Foundation
open Critical.Rotation (EnergyPoint Plane)
open NonGaussian.Harmonic.Spectrum (Law energy kernel_norm place)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinatePacketTransverse packetEnergyFourierKernel)

variable {σ : Measure EnergyPoint} {t : ℝ}

private theorem kernel_memLp_top (hσ : ∀ᵐ z ∂σ, 0 ≤ z.1) (ht : 0 ≤ t) (y : Plane) :
    MemLp (packetEnergyFourierKernel t y) ⊤ σ := by
  refine memLp_top_of_bound (by unfold packetEnergyFourierKernel; fun_prop) 1 ?_
  filter_upwards [hσ] with z hz
  rw [kernel_norm]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht hz))

def packetMultiplier (hσ : ∀ᵐ z ∂σ, 0 ≤ z.1) (ht : 0 ≤ t) (y : Plane) :
    Lp ℂ 2 σ →L[ℂ] Lp ℂ 2 σ :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL σ ⊤ 2 2 ((kernel_memLp_top hσ ht y).toLp _)

theorem packetMultiplier_apply (hσ : ∀ᵐ z ∂σ, 0 ≤ z.1) (ht : 0 ≤ t) (y : Plane)
    (X : Lp ℂ 2 σ) :
    ⇑(packetMultiplier hσ ht y X) =ᵐ[σ] fun z => packetEnergyFourierKernel t y z * X z := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2)
    ((kernel_memLp_top hσ ht y).toLp _) X, (kernel_memLp_top hσ ht y).coeFn_toLp] with z hz he
  exact hz.trans (by rw [he]; rfl)

variable {G : Point 2 → ℝ} (hσ : Law G σ)

private def shiftSite (ht : 0 ≤ t) (y : Plane) (z : Embedding.Site) : Embedding.Site :=
  (⟨t + z.1.val, add_pos_of_nonneg_of_pos ht z.1.property⟩, y + z.2)

private theorem packetMultiplier_packet (ht : 0 ≤ t) (y : Plane) (z : Embedding.Site) :
    packetMultiplier (energy hσ.cone) ht y (Embedding.packet hσ z) =
      Embedding.packet hσ (shiftSite ht y z) := by
  apply Lp.ext
  filter_upwards [packetMultiplier_apply (energy hσ.cone) ht y (Embedding.packet hσ z),
    Embedding.packet_apply hσ z, Embedding.packet_apply hσ (shiftSite ht y z)] with p hm hz hw
  rw [hm, hz, hw, Embedding.packet_mul]
  rfl

variable {M : MomentFamily 2} {K : Rotation.Kernel 2} {c : ℝ} {hr : Rotation.JointMirrors M}

theorem orbit_intertwines (hd : Rotation.ChartDensity M K)
    (J : Lp ℂ 2 σ →ₗᵢ[ℂ] (hr.axis 0).gram.Space)
    (hJ : ∀ z, J (Embedding.packet hσ z) = Embedding.spin (hr.axis 0) c z)
    (ht : 0 ≤ t) (y : Plane) (X : Lp ℂ 2 σ) :
    Rotation.orbit (hr.axis 0) t y (J X) = J (packetMultiplier (energy hσ.cone) ht y X) := by
  have he : (Rotation.orbit (hr.axis 0) t y).comp J.toContinuousLinearMap =
      J.toContinuousLinearMap.comp (packetMultiplier (energy hσ.cone) ht y) := by
    refine ContinuousLinearMap.ext_on (Embedding.packet_total hσ) ?_
    rintro _ ⟨z, rfl⟩
    change Rotation.orbit (hr.axis 0) t y (J (Embedding.packet hσ z)) =
      J (packetMultiplier (energy hσ.cone) ht y (Embedding.packet hσ z))
    rw [packetMultiplier_packet hσ, hJ, hJ]
    simp only [Embedding.spin, map_smul]
    rw [hd.point_translate (hr.axis 0) _ (Embedding.single_positive z) t ht y]
    congr 2
    funext j
    simp only [Embedding.single, shiftSite, place, add_smul, map_add]
    abel
  exact congrArg (fun A : Lp ℂ 2 σ →L[ℂ] (hr.axis 0).gram.Space => A X) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
end
