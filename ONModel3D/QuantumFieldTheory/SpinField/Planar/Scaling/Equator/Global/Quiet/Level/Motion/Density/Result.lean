module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Density.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Density.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Path.Centre

/-! Apply the chart intertwining relation to independent
neighbourhoods in every real word and then to all vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Path

open Critical QFTInfra.Foundation Filter MeasureTheory Set
open Projection (Inside)
open Chart (domain hyper polar face Image Admissible)
open Tube (Windows kernel slot wave centre)
open scoped Real ContDiff Topology
open QFTInfra.WightmanAxiom
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Critical.Interaction
open Planar.Recovery.Plane (space project halfSpace future past recordSpace)
open UniqueCFT (OrderedTest)
open FirstZero (RegularLaw)
open Stress.Multiple.Expansion.Window (kelvin kelvin_acts)
open UniqueCFT.Kelvin (Good)

variable {Q : FieldLaw 2} (hQ : RegularLaw Q) {Δ : ℝ} (hd : Scales Q Δ)
    (hc : Stress.ConformalLaw Q Δ) (hm : halfSpace Q future ⊓ halfSpace Q past = recordSpace Q)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}
    (hr : A.IsRegular) (ha : ∀ i, A.adjoint i = i) (hw : A.Represents W)
    (hW : IsWightmanMultiplet W) {n : ℕ} {l : Fin n → Fin 2} {s t r : ℝ}
    {z : ℂ} {f g : Fin n → RealTest} {v : E}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {I : E →ₗᵢ[ℂ] space Q} {j : space Q →ₗᵢ[ℂ] H} {C M : Conjugation H}

theorem undo (Δ : ℝ) (hs : 0 < s) (f : RealTest) :
    stretch Δ (inv_pos.mpr hs) (stretch Δ hs f) = f := by
  refine SchwartzMap.ext fun x => ?_
  rw [stretch_apply,stretch_apply,smul_inv_smul₀ hs.ne',Real.inv_rpow hs.le,inv_inv,
    mul_inv_cancel_left₀ (Real.rpow_pos_of_pos hs _).ne']

omit [CompleteSpace E] in
theorem unit_reading (A : JointField 2 E (Fin 2)) (Δ : ℝ) (hs : 0 < s)
    (l : Fin n → Fin 2) (g : Fin n → RealTest) :
    value (unit Δ hs A) (reading l fun i => stretch Δ hs (g i)) =
      value A (reading l g) := by
  rw [unit,rescaled_value,reading,List.map_ofFn,reading]
  simp only [Function.comp_def,undo]

include hW in
theorem on_plane (hs : 0 < s) (hI : Reads hQ hr ha hw I) (hi : Function.Surjective I)
    (hC : RealWords hQ C j)
    (hM : ∀ {v w}, Inverted Δ v w →
      M.act (j (I (value (unit Δ hs A) v))) = j (I (value (unit Δ hs A) w)))
    (x : space Q) : M.act (C.act (j x)) = j (atRadius hd hc hm hs x) := by
  let u : H ≃ₗᵢ[ℂ] H := C.act.trans M.act
  let B := (u.toLinearIsometry.comp (j.comp I)).toContinuousLinearMap
  let D := (j.comp ((atRadius hd hc hm hs).toLinearIsometry.comp I)).toContinuousLinearMap
  obtain ⟨y,rfl⟩ := hi x
  refine patch_eq hr ha hw hW B D ?_ y
  intro m
  obtain ⟨b,δ,-,hb,-⟩ := Chart.exists_separated m
  refine ⟨fun i => (b i).patch s,_,fun i => (b i).patch_near hs,fun l g hg => ?_⟩
  obtain ⟨f,hf,he⟩ := hb.charts Δ hs hg
  have h := on_chart hQ hd hc hm hr ha hw hW hs hf hI hC hM l he
  rw [unit_reading] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Path
