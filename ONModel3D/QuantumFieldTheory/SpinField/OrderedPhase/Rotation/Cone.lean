module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.DiagonalSlice
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Cone

/-! Two diagonal packets give the two bounded continuations of one
coordinate trace. The common displacement is already included in the
coordinate packet, so the trace uses zero additional delay. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation

open MeasureTheory QFTInfra.Foundation
open NonzeroQFT (coordinateSpectralCone)
open Critical.Rotation
  (Slice Cross rightPlane spatialTrace support_cone)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (SpaceTimeHankelPositive coordinatePacketTransverse packetEnergyFourier packetEnergyFourierKernel)

local notation "P" => EuclideanSpace ℝ (Fin 2)

variable {C : Point 2 → ℝ}

private theorem shifted_slice (hc : Continuous C) (hb : ∃ B : ℝ, ∀ x, |C x| ≤ B)
    {d : ℝ} {a b : Point 2} (hp : SpaceTimeHankelPositive
      (fun t (y : P) => (C ((d+t) • a + (y 0) • b) : ℂ))) :
    Nonempty (Slice rightPlane (fun u v => (C ((d+u) • a + (d+v) • b) : ℂ))) := by
  obtain ⟨B,hB⟩ := hb
  obtain ⟨f⟩ := slice_of_packet hp (by simp only [Function.uncurry_def]; fun_prop)
    ⟨B,fun _ _ _ => by rw [Complex.norm_real,Real.norm_eq_abs]; exact hB _⟩
  refine ⟨fun z v => f.value z (d+v),f.bound,f.nonneg,?_,fun v => f.diff (d+v),
    fun z hz v => f.size z hz (d+v),?_⟩
  · exact f.continuous.comp
      (continuous_fst.prodMk (continuous_const.add continuous_snd)).continuousOn
      (fun _ hz => ⟨hz.1,Set.mem_univ _⟩)
  · intro u hu v
    simpa using f.trace u hu (d+v)

private theorem diagonal_cross (hc : Continuous C) (hb : ∃ B : ℝ, ∀ x, |C x| ≤ B)
    {i j : Fin 3} {d : ℝ} (hp : SpaceTimeHankelPositive
      (fun t (y : P) => (C ((d+t) • plus i j + (y 0) • minus i j) : ℂ)))
    (hm : SpaceTimeHankelPositive
      (fun t (y : P) => (C ((d+t) • minus i j + (y 0) • plus i j) : ℂ))) :
    Cross rightPlane (fun u v => (C (frameShift i j d u v) : ℂ)) := by
  have he (u v : ℝ) : (d+u) • plus i j + (d+v) • minus i j = frameShift i j d u v := by
    unfold plus minus frameShift
    module
  have he' (u v : ℝ) : (d+v) • minus i j + (d+u) • plus i j = frameShift i j d u v :=
    (add_comm _ _).trans (he u v)
  constructor
  · simpa only [he] using shifted_slice hc hb hp
  · simpa only [he',Function.swap] using shifted_slice hc hb hm

theorem exists_cone_spectrum (hc : Continuous C) (hb : ∃ B : ℝ, ∀ x, |C x| ≤ B)
    (i : Fin 3) (d : ℝ) (ha : SpaceTimeHankelPositive
      (fun t y => (C ((d+t) • axis i + coordinatePacketTransverse i y) : ℂ)))
    (hp : ∀ j : Fin 3, i ≠ j → SpaceTimeHankelPositive
      (fun t (y : P) => (C ((d+t) • plus i j + (y 0) • minus i j) : ℂ)))
    (hm : ∀ j : Fin 3, i ≠ j → SpaceTimeHankelPositive
      (fun t (y : P) => (C ((d+t) • minus i j + (y 0) • plus i j) : ℂ))) :
    ∃ σ : FiniteMeasure (ℝ × P), σ.toMeasure.support ⊆ coordinateSpectralCone ∧
      σ.toMeasure.real Set.univ = C (d • axis i) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ y, packetEnergyFourier σ t y =
        (C ((d+t) • axis i + coordinatePacketTransverse i y) : ℂ) := by
  obtain ⟨B,hB⟩ := hb
  obtain ⟨σ,hσ,hF⟩ := exists_joint_spectrum ha (by simp only [Function.uncurry_def]; fun_prop)
    ⟨B,fun _ _ _ => by rw [Complex.norm_real,Real.norm_eq_abs]; exact hB _⟩
  refine ⟨σ,support_cone hσ ?_,?_,hF⟩
  · intro k
    have hne := (Fin.succAbove_ne i k).symm
    have hx := diagonal_cross hc ⟨B,hB⟩ (hp _ hne) (hm _ hne)
    refine ⟨0,_,le_rfl,hx,?_⟩
    intro u v hu hv
    rw [spatialTrace,zero_add,hF _ (by positivity),coordinate_single]
    rfl
  · simpa [packetEnergyFourier,packetEnergyFourierKernel,Measure.real] using
      congrArg Complex.re (hF 0 le_rfl 0)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation
end
