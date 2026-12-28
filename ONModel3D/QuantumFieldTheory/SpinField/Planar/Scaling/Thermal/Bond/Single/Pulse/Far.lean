module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Pulse.Scale

/-! Moving the normalized pulse one unit and doubling it
produces an actual dipole supported outside the closed unit box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Pulse

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Pairing (integrableWords_of_limit)
open Collision (HasProducts)
open QFTInfra.Foundation (Point)
open scoped InnerProductSpace Topology BoundedContinuousFunction

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {hS : IsRawField S} {u : ℕ → ℕ} {hu : ∀ i, 0 < u i} {a ε : ℝ}

def centerPoint : Point 2 := fun j => (endSite 1 j : ℝ)

def slide (f : RealTest) : RealTest := SchwartzMap.compSubConstCLM ℝ centerPoint f

variable (X : Pulse) (hQ : HasProducts Q) (Δ d : ℝ) (s : Spacing)

def translated : Pulse := { X with pair := (slide X.pair.1,slide X.pair.2) }

def far : Pulse := X.translated.scale Δ 0 ⟨2,zero_lt_two⟩

theorem slide_read (g : RealTest) (ω : Field 2) :
    magnetic ω (slide g) = magnetic (fieldShift ω) g := by
  have he (i : Fin (2:ℕ+)) : componentTest i (slide g) =
      Selection.Reference.translate (endSite 1) (componentTest i g) := by
    apply SchwartzMap.ext
    intro x
    rfl
  simp only [magnetic,he]
  rfl

theorem translated_value (hi : Invariant Q) :
    X.translated.value hQ = motion hi (X.value hQ) := by
  apply Lp.ext
  refine (X.translated.value_ae hQ).trans ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_compMeasurePreserving (X.value hQ) hi).symm
  refine EventuallyEq.trans ?_ (hi.quasiMeasurePreserving.ae_eq_comp (X.value_ae hQ)).symm
  exact Eventually.of_forall fun ω => by
    simp only [translated,Infrared.Dipole.read,slide_read,Function.comp_apply]

theorem far_value (hs : Scales Q Δ) (hi : Invariant Q) :
    (X.far Δ).value hQ = action hs ⟨2,zero_lt_two⟩ (motion hi (X.value hQ)) := by
  rw [far,scale_value X.translated hQ Δ _ _ hs,X.translated_value hQ hi,
    neg_zero,Real.rpow_zero,one_smul]

theorem leg_window {g : RealTest} (hg : Collision.Window g) :
    Collision.Window (leg Δ s g) := by
  have ht : HasCompactSupport ⇑(Dilation.probe (reciprocalScale s) g) :=
    hg.1.comp_homeomorph (Dilation.space (reciprocalScale s)).toHomeomorph
  refine ⟨HasCompactSupport.smul_left (f := fun _ => s.val^(Δ-3)) ht,fun x => ?_⟩
  exact mul_nonneg (Real.rpow_nonneg s.property.le _) (hg.2 (s.val⁻¹ • x))

theorem scaled (ha : X.pair.Admissible) : (X.scale Δ d s).pair.Admissible :=
  ⟨leg_window Δ s ha.1,leg_window Δ s ha.2⟩

theorem moved (ha : X.pair.Admissible) : (X.far Δ).pair.Admissible := by
  have ht {g : RealTest} (hg : Collision.Window g) : Collision.Window (slide g) :=
    ⟨hg.1.comp_homeomorph (Homeomorph.subRight centerPoint),fun x => hg.2 (x-centerPoint)⟩
  exact X.translated.scaled Δ 0 _ ⟨ht ha.1,ht ha.2⟩

theorem outside (ha : a ≤ 1) (hs : X.supported a) : (X.far Δ).pair.Outside := by
  intro x hx
  let z := (2:ℝ)⁻¹ • x
  have hz : ‖z‖ ≤ 1/2 := by
    unfold z
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2⁻¹)]
    linarith only [hx]
  have hp : 1 ≤ ‖centerPoint‖ := by
    simpa [centerPoint,endSite] using norm_le_pi_norm centerPoint 1
  have hr : radius (z-centerPoint) ∉ Set.Ioo (a/4) (a/2) := by
    intro hr
    have hh := norm_le_norm_sub_add centerPoint z
    rw [norm_sub_rev] at hh
    linarith only [hh,hz,hp,ha,(Collision.norm_le_radius (z-centerPoint)).trans_lt hr.2]
  change (2:ℝ)^(Δ-3) * X.pair.1 (z-centerPoint) = 0 ∧
    (2:ℝ)^(Δ-3) * X.pair.2 (z-centerPoint) = 0
  simp only [(hs _ hr).1,(hs _ hr).2,mul_zero,and_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Pulse
end
