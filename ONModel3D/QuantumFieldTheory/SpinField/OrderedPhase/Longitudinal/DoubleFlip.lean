module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.PlanarAmplitude

/-! Two independent coordinate signs for longitudinal-zero/short.md, line 15,
and os/vector/shear.md, lines 51–62. The two isometries are composed even
when the indices coincide. The product reference law is preserved sitewise. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open MeasureTheory StatisticalMechanics.PhaseDiagram
open Critical.AxialComparison (bySign bySign_apply)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)

variable {N : ℕ+} {i j k : Fin N} {T : Type}

def doubleFlipIsometry (i j : Fin N) (u v : Bool) : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N :=
  LinearIsometryEquiv.piLpCongrRight 2 fun k =>
    (bySign (if k = i then u else true)).trans (bySign (if k = j then v else true))

def doubleFlip (i j : Fin N) (u v : Bool) (s : Spin N) : Spin N :=
  rotateSpin (doubleFlipIsometry i j u v) s

theorem doubleFlip_apply (i j k : Fin N) (u v : Bool) (s : Spin N) :
    (doubleFlip i j u v s).val k =
      s.val k * sign (if k = i then u else true) * sign (if k = j then v else true) := by
  change bySign (if k = j then v else true) (bySign (if k = i then u else true) (s.val k)) = _
  rw [bySign_apply, bySign_apply]

theorem doubleFlip_first (h : i ≠ j) (u v : Bool) (s : Spin N) :
    (doubleFlip i j u v s).val i = s.val i * sign u := by
  simp [doubleFlip_apply, h, sign]

theorem doubleFlip_second (h : i ≠ j) (u v : Bool) (s : Spin N) :
    (doubleFlip i j u v s).val j = s.val j * sign v := by
  simp [doubleFlip_apply, h.symm, sign]

theorem doubleFlip_other (hki : k ≠ i) (hkj : k ≠ j) (u v : Bool) (s : Spin N) :
    (doubleFlip i j u v s).val k = s.val k := by
  simp [doubleFlip_apply, hki, hkj, sign]

theorem continuous_doubleFlip (i j : Fin N) (u v : Bool) : Continuous (doubleFlip i j u v) :=
  (rotateSpin (doubleFlipIsometry i j u v)).continuous

theorem doubleFlip_preserving (i j : Fin N) (u v : Bool) :
    MeasurePreserving (doubleFlip i j u v) (sphereLaw N) (sphereLaw N) :=
  rotateSpin_measurePreserving (doubleFlipIsometry i j u v)

def flipSites (i j : Fin N) (ξ ζ : T → Bool) (η : T → Spin N) : T → Spin N :=
  fun x => doubleFlip i j (ξ x) (ζ x) (η x)

theorem continuous_flipSites (i j : Fin N) (ξ ζ : T → Bool) :
    Continuous (flipSites i j ξ ζ) :=
  continuous_pi fun x => (continuous_doubleFlip i j (ξ x) (ζ x)).comp (continuous_apply x)

theorem flipSites_preserving [Fintype T] (i j : Fin N) (ξ ζ : T → Bool) :
    MeasurePreserving (flipSites i j ξ ζ) (spinProduct N T) (spinProduct N T) :=
  measurePreserving_pi (fun _ : T => sphereLaw N) (fun _ => sphereLaw N)
    (f := fun x => doubleFlip i j (ξ x) (ζ x)) (fun _ => doubleFlip_preserving _ _ _ _)

theorem flipSites_measurableEmbedding [Fintype T] (i j : Fin N) (ξ ζ : T → Bool) :
    MeasurableEmbedding (flipSites i j ξ ζ) :=
  (Homeomorph.piCongrRight fun x =>
    rotateSpin (doubleFlipIsometry i j (ξ x) (ζ x))).measurableEmbedding

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
