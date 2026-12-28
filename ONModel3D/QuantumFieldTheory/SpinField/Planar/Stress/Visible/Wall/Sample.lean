module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Wall.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Endpoint.Sample

/-! # The endpoint norms are first absolute moments in free volumes -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Wall


open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist NonGaussian WallGate
open XY.Current (internalBonds mem_internal)

variable {Ω S T : Finset Site} {p r n i : ℕ} {C : ℝ}

variable {F G : Observable}

/-- The true two-sided average, before either cut. -/
theorem chain_sample (o : ↥Ω) (hp : 1 ≤ p) (hΩ : box (96*s p n) ⊆ Ω)
    (hf : Continuous F) (hg : Continuous G)
    (hF : DependsOn F (box (2*p) : Set Site))
    (hG : DependsOn G (box (96*s p n) : Set Site)ᶜ) :
    Determinant.pair (XY.product ↥Ω) (density o p) (kernel o p)
      (entry o p (sample Ω F)) (exit o p n (sample Ω G)) n =
        ∫ σ, F σ * G σ ∂(volumeLaw betaChi Ω 0 (exterior 0)).toMeasure := by
  have hs : DependsOn (sample Ω F) (region Ω (box (2*p)) : Set ↥Ω) :=
    fun _ _ he => sample_depends (fits_zero hΩ (by omega)) hF _ _ he
  rw [chain o hp hΩ (continuous_sample hf) (continuous_sample hg) hs (sample_exterior hG Ω)]
  refine average_sample o le_rfl (hf.fun_mul hg) ?_
  intro x y he
  have hxy : x = y := funext fun i => he i (mem_region.mpr i.property)
  rw [hxy]

def moment (D : Finset Site) (F : Observable) : ℝ :=
  ∫ σ, |F σ| ∂(volumeLaw betaChi D 0 (exterior 0)).toMeasure

theorem moment_nonneg (D : Finset Site) (F : Observable) : 0 ≤ moment D F :=
  integral_nonneg fun _ => abs_nonneg _

theorem Budget.entry_le (h : Budget C) (o : ↥Ω) (hp : 1 ≤ p) (hΩ : box (16*p) ⊆ Ω)
    (hf : Continuous F) (hF : DependsOn F (box (2*p) : Set Site)) (x : ↥Ω → Circle) :
    |entry o p (sample Ω F) x| ≤ C * moment (box (8*p)) F := by
  have hs : DependsOn (sample Ω F) (region Ω (box (2*p)) : Set ↥Ω) :=
    fun _ _ he => sample_depends ((Angle.box_le_box (by omega)).trans hΩ) hF _ _ he
  have hm := hs.mono (Finset.coe_subset.mpr (region_mono
    (Angle.box_le_box (by omega : 2*p ≤ 8*p))))
  refine (h.first o hp hΩ (continuous_sample hf) hs x).trans_eq (congrArg (C * ·) ?_)
  exact average_sample o ((Angle.box_le_box (by omega : 8*p ≤ 16*p)).trans hΩ) hf.abs
    (fun _ _ he => congrArg abs (hm he))

theorem Budget.exit_le (h : Budget C) (o : ↥Ω) (hp : 1 ≤ p) (hΩ : box (96*s p n) ⊆ Ω)
    (hg : Continuous G) (hG : DependsOn G (box (96*s p n) : Set Site)ᶜ)
    (x : ↥Ω → Circle) :
    |exit o p n (sample Ω G) x| ≤ C * moment (Ω \ box (32*s p n)) G := by
  have he := sample_exterior hG Ω
  have hi : Ω \ box (96*s p n) ⊆ Ω \ box (32*s p n) := by
    intro z hz
    obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hz
    exact Finset.mem_sdiff.mpr ⟨ha,fun h => hb (Angle.box_le_box (by omega) h)⟩
  have hm := he.mono (Finset.coe_subset.mpr (region_mono hi))
  refine (h.last o (s_pos hp n) (fits hΩ le_rfl (by omega))
    (continuous_sample hg) he x).trans_eq (congrArg (C * ·) ?_)
  exact average_sample o (show Ω \ box (32*s p n) ⊆ Ω from Finset.sdiff_subset) hg.abs
    (fun _ _ hu => congrArg abs (hm hu))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Wall
end
