module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Cone
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.MirrorCross
public import NonzeroQFT.SpectralPacketFrame

/-! Both diagonal continuations force the coordinate cone for any
finite sum of labelled compact products having a positive joint spectrum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open MeasureTheory Filter QFTInfra.Foundation
open NonzeroQFT
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (clusterTensor coordinatePacketTransverse coordinatePacketTransverse_apply
    packetEnergyFourier)

/-- Scalar displacement along one of the two ordered transverse axes. -/
theorem coordinate_single (i : Fin 3) (j : Fin 2) (x : ℝ) :
    coordinatePacketTransverse i (EuclideanSpace.single j x) = x • axis (i.succAbove j) := by
  rw [coordinatePacketTransverse_apply]
  fin_cases j <;> simp [axis]

variable {N : ℕ+} {M : MomentFamily N} {μ : FiniteMeasure EnergyPoint}

theorem JointMirrors.support (hr : JointMirrors M) (i : Fin 3)
    {ι : Type*} [Fintype ι] {s t : ι → ℕ}
    (a : (p : ι) → Fin (s p) → Fin N) (b : (p : ι) → Fin (t p) → Fin N)
    (F : (p : ι) → Test 2 (s p)) (G : (p : ι) → Test 2 (t p))
    (hF : ∀ p, HasCompactSupport ⇑(F p)) (hG : ∀ p, HasCompactSupport ⇑(G p))
    (w : ι → ℂ) (hμ : ∀ᵐ q ∂μ.toMeasure, 0 ≤ q.1)
    (he : ∀ r : ℝ, 0 < r → ∀ y : EuclideanSpace ℝ (Fin 2),
      packetEnergyFourier μ r y = ∑ p, w p *
        M (s p+t p) (Fin.append (a p) (b p)) (clusterTensor (F p) (G p)
          (r • Rotation.axis i + coordinatePacketTransverse i y))) :
    μ.toMeasure.support ⊆ coordinateSpectralCone := by
  apply support_cone hμ
  intro j
  have hx := hr.cross_sum (Fin.succAbove_ne i j).symm a b F G hF hG w
  obtain ⟨r,hr₀,hh⟩ := ((eventually_gt_atTop (0:ℝ)).and hx).exists
  refine ⟨2*r,_,by positivity,hh,?_⟩
  intro u v hu hv
  rw [spatialTrace,he _ (by positivity),coordinate_single]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
