module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wall.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Endpoint.Sample

/-! Actual free laws on the two endpoint regions give the two absolute
moments. Every occurrence of a free law has the same row temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wall

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Visible
open Stress.Fixed.Construction.Visible.Wall
open LayerBridge.Twist NonGaussian WallGate
open XY.Current (internalBonds mem_internal)

variable {Ω S T : Finset Site} {p r n i : ℕ} {β C : ℝ}

variable {F G : Observable} {A : Finset Site}

section
variable (β)


theorem average_sample (o : ↥Ω) (hA : A ⊆ Ω) (hf : Continuous F)
    (hd : DependsOn (sample Ω F) (region Ω A : Set ↥Ω)) :
    Twist.average (induced β o A) (sample Ω F) =
      ∫ σ, F σ ∂(volumeLaw β A 0 (exterior 0)).toMeasure := by
  have hg : Continuous (F ∘ reset (A : Set Site)) := hf.comp (reset_continuous _)
  have hs : DependsOn (F ∘ reset (A : Set Site)) (A : Set Site) :=
    fun _ _ h => congrArg F (reset_depends _ h)
  rw [sample_reset hd, average_induced β o hA hg hs]
  have he (η : Pattern 2 A) :
      reset (A : Set Site) (fillRegion A (exterior 0) η) = fillRegion A (exterior 0) η := by
    funext x
    by_cases hx : x ∈ A <;> simp [reset, fillRegion, hx]
  change (∫ σ, (⟨_, hg⟩ : C(SpinConfiguration 2, ℝ)) σ
    ∂(volumeLaw β A 0 (exterior 0)).toMeasure) =
      ∫ σ, (⟨_, hf⟩ : C(SpinConfiguration 2, ℝ)) σ
        ∂(volumeLaw β A 0 (exterior 0)).toMeasure
  rw [integral_volumeLaw, integral_volumeLaw]
  simp only [ContinuousMap.coe_mk, Function.comp_apply, he]

/-- The true two-sided average, before either cut. -/
theorem chain_sample (o : ↥Ω) (hp : 1 ≤ p) (hΩ : box (96*s p n) ⊆ Ω)
    (hf : Continuous F) (hg : Continuous G)
    (hF : DependsOn F (box (2*p) : Set Site))
    (hG : DependsOn G (box (96*s p n) : Set Site)ᶜ) :
    Determinant.pair (XY.product ↥Ω) (density β o p) (kernel β o p)
      (entry β o p (sample Ω F)) (exit β o p n (sample Ω G)) n =
        ∫ σ, F σ * G σ ∂(volumeLaw β Ω 0 (exterior 0)).toMeasure := by
  have hs : DependsOn (sample Ω F) (region Ω (box (2*p)) : Set ↥Ω) :=
    fun _ _ he => sample_depends (fits_zero hΩ (by omega)) hF _ _ he
  rw [chain β o hp hΩ (continuous_sample hf) (continuous_sample hg) hs (sample_exterior hG Ω)]
  refine average_sample β o le_rfl (hf.fun_mul hg) ?_
  intro x y he
  have hxy : x = y := funext fun i => he i (mem_region.mpr i.property)
  rw [hxy]

def moment (D : Finset Site) (F : Observable) : ℝ :=
  ∫ σ, |F σ| ∂(volumeLaw β D 0 (exterior 0)).toMeasure

theorem moment_nonneg (D : Finset Site) (F : Observable) : 0 ≤ moment β D F :=
  integral_nonneg fun _ => abs_nonneg _

end

theorem Budget.entry_le (h : Budget β C) (o : ↥Ω) (hp : 1 ≤ p) (hΩ : box (16*p) ⊆ Ω)
    (hf : Continuous F) (hF : DependsOn F (box (2*p) : Set Site)) (x : ↥Ω → Circle) :
    |entry β o p (sample Ω F) x| ≤ C * moment β (box (8*p)) F := by
  have hs : DependsOn (sample Ω F) (region Ω (box (2*p)) : Set ↥Ω) :=
    fun _ _ he => sample_depends ((Angle.box_le_box (by omega)).trans hΩ) hF _ _ he
  have hm := hs.mono (Finset.coe_subset.mpr (region_mono
    (Angle.box_le_box (by omega : 2*p ≤ 8*p))))
  refine (h.first o hp hΩ (continuous_sample hf) hs x).trans_eq (congrArg (C * ·) ?_)
  exact average_sample β o ((Angle.box_le_box (by omega : 8*p ≤ 16*p)).trans hΩ) hf.abs
    (fun _ _ he => congrArg abs (hm he))

theorem Budget.exit_le (h : Budget β C) (o : ↥Ω) (hp : 1 ≤ p) (hΩ : box (96*s p n) ⊆ Ω)
    (hg : Continuous G) (hG : DependsOn G (box (96*s p n) : Set Site)ᶜ)
    (x : ↥Ω → Circle) :
    |exit β o p n (sample Ω G) x| ≤ C * moment β (Ω \ box (32*s p n)) G := by
  have he := sample_exterior hG Ω
  have hi : Ω \ box (96*s p n) ⊆ Ω \ box (32*s p n) := by
    intro z hz
    obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hz
    exact Finset.mem_sdiff.mpr ⟨ha,fun h => hb (Angle.box_le_box (by omega) h)⟩
  have hm := he.mono (Finset.coe_subset.mpr (region_mono hi))
  refine (h.last o (s_pos hp n) (fits hΩ le_rfl (by omega))
    (continuous_sample hg) he x).trans_eq (congrArg (C * ·) ?_)
  exact average_sample β o (show Ω \ box (32*s p n) ⊆ Ω from Finset.sdiff_subset) hg.abs
    (fun _ _ hu => congrArg abs (hm hu))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wall
end
