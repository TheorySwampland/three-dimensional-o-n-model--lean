module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Path.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Tube.Bridge

/-! Match the ordered products with the middle line of the strip.
Continuation identifies the linear product of the two conjugations
on magnetic words supported in the admissible charts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Path

open Critical QFTInfra.Foundation Filter MeasureTheory Set
open Projection (Inside)
open Chart (domain hyper polar face Image Admissible)
open Tube (Windows kernel slot wave centre)
open scoped Real ContDiff Topology
open QFTInfra.WightmanAxiom
open UniqueCFT.GNS.Spectrum.Wick (wordLaplace)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open scoped ComplexConjugate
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
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {I : E →ₗᵢ[ℂ] space Q} {j : space Q →ₗᵢ[ℂ] H} {C M : Conjugation H} {F G : ℂ → E}

/-- The Euclidean reconstruction identity. -/
def Reads (I : E →ₗᵢ[ℂ] space Q) : Prop :=
  ∀ {m : ℕ} (l : Fin m → Fin 2) (u : OrderedTest m) {x},
    Carries hr ha hw l (wordLaplace u) x → I x = project Q (sampleWord hQ l u)

/-- The real structure of the plane fixes the real ordered words. -/
def RealWords (C : Conjugation H) (j : space Q →ₗᵢ[ℂ] H) : Prop :=
  ∀ {m : ℕ} (l : Fin m → Fin 2) (u : OrderedTest m),
    C.act (j (project Q (sampleWord hQ l u))) = j (project Q (sampleWord hQ l u))

theorem middle (hs : 0 < s) (h : Admissible f) (hI : Reads hQ hr ha hw I)
    (hC : RealWords hQ C j)
    (hF : Follows hr ha hw Δ s l h.toWindows F) (hG : Follows hr ha hw Δ s l (h.windows Δ) G)
    (r : ℝ) (hr' : r < 0) :
    C.act (j (I (F (centre r)))) = j (I (F (centre r))) ∧
      atRadius hd hc hm hs (I (F (centre r))) = I (G (centre r)) := by
  have ht := Real.exp_pos r
  choose u hu using fun i => Chart.exists_test (b := true) ht.ne'
    (Chart.polar_injOn ht (Real.exp_le_one_iff.mpr hr'.le)) (Chart.inside h.toWindows i)
  have hv (i) := (hu i).kelvin Δ (Chart.inside h.toWindows i)
  have hz := Tube.middle_subset (Tube.centre_mem hr')
  have he := hI l _ (euclidean hr ha hw Δ hs h.toWindows hr' hu (hF _ hz))
  have he' := hI l _ (euclidean hr ha hw Δ hs (h.windows Δ) hr' hv (hG _ hz))
  rw [map_smul I] at he he'
  have hn := pow_ne_zero n (Complex.ofReal_ne_zero.mpr ht.ne')
  constructor
  · have hx := hC l (Chart.dilate Δ hs (Chart.ordered h.toWindows hr' hu))
    rw [← he,map_smul j,map_smulₛₗ C.act,map_pow,Complex.conj_ofReal] at hx
    exact smul_right_injective H hn hx
  · have hx := atRadius_sample hQ hd hc hm hs l (u := Chart.ordered h.toWindows hr' hu)
      (v := Chart.ordered (h.windows Δ) hr' hv) fun _ => rfl
    rw [← he,← he',map_smul] at hx
    exact smul_right_injective (space Q) hn hx

include hW in
theorem on_chart [CompleteSpace H] (hs : 0 < s) (h : Admissible f) (hI : Reads hQ hr ha hw I)
    (hC : RealWords hQ C j)
    (hM : ∀ {v w}, Inverted Δ v w →
      M.act (j (I (value (unit Δ hs A) v))) = j (I (value (unit Δ hs A) w)))
    (l : Fin n → Fin 2) (he : ∀ i, Image false 1 (f i) (g i)) :
    M.act (C.act (j (I (value (unit Δ hs A) (reading l g))))) =
      j (atRadius hd hc hm hs (I (value (unit Δ hs A) (reading l g)))) := by
  obtain ⟨F,dF,cF,hF⟩ := Tube.exists_packet hr ha hw l (weights_windows Δ s h.toWindows) hs
  obtain ⟨G,dG,cG,hG⟩ := Tube.exists_packet hr ha hw l (weights_windows Δ s (h.windows Δ)) hs
  let J := j.comp I
  let B := j.comp ((atRadius hd hc hm hs).toLinearIsometry.comp I)
  rw [← start hr ha hw hW Δ hs h.toWindows he (hF _ Tube.zero_mem)]
  refine Tube.bridge (M := M) (C := C)
    (J.toContinuousLinearMap.differentiable.comp_differentiableOn dF) (J.continuous.comp_continuousOn cF)
    (J.toContinuousLinearMap.differentiable.comp_differentiableOn dG) (J.continuous.comp_continuousOn cG)
    (B.toContinuousLinearMap.differentiable.comp_differentiableOn dF) (B.continuous.comp_continuousOn cF)
    (real_boundary hr ha hw hW (J := J) hs h hM hF hG) (fun r h' => ?_)
  have hh := middle hQ hd hc hm hr ha hw hs h hI hC hF hG r h'
  exact ⟨hh.1,congrArg j hh.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Path
