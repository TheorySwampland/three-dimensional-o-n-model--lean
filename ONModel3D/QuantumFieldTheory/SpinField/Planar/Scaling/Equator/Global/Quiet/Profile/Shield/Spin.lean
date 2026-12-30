module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Shield.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Price.Field

/-! Read the covariance estimate in the physical spin variables with
the same applied field on both exterior free graphs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Shield

open NonGaussian MeasureTheory StatisticalMechanics StatisticalMechanics.LayerBridge
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap

variable {Ω D : Finset Site} {a : Site → ℝ} {R n : ℕ} {k : ℝ} {F G : Observable}

def cov (D : Finset Site) (a : Site → ℝ) (F G : Observable) : ℝ :=
  Price.mean D a (F*G) - Price.mean D a F * Price.mean D a G

private theorem field_eq (hD : D ⊆ Ω) (a : Site → ℝ) :
    Price.weight D a = Price.weight Ω (part D a) := by
  rw [← Price.weight_eq hD (a := part D a) (fun _ hx => ite_eq_right hx)]
  funext σ
  simp [Price.weight,Screen.Positive.Exterior.signal,part]

theorem average_graph (o : ↥Ω) (hD : D ⊆ Ω) (a : Site → ℝ)
    (hF : Continuous F) (hf : DependsOn F (D : Set Site)) :
    Twist.average (graph o D a) (sample Ω F) = Price.mean D a F := by
  have hs : DependsOn (Price.weight D a) (D : Set Site) := by
    rw [field_eq hD]
    exact Price.weight_support Ω fun _ hx => ite_eq_right hx
  have hc : Continuous (Price.weight D a) := Screen.Positive.Exterior.continuous_signal ..
  have he : sample Ω (Price.weight D a) = Pressure.field (part D a) := by
    rw [field_eq hD]
    funext z
    simpa [Screen.Positive.tilt,Screen.Dose.weight,Price.weight] using
      congrFun (Screen.Positive.Exterior.sample_signal (Ω := Ω) 1 (part D a) 0) z
  have hh : DependsOn (fun σ => F σ * Price.weight D a σ) (D : Set Site) :=
    fun _ _ he => congrArg₂ (· * ·) (hf he) (hs he)
  have h := Pressure.average_tilt (W := induced betaChi o D) (Twist.continuous_graphWeight ..)
    (Twist.graphWeight_pos _ _ _) (sample Ω (Price.weight D a)) (sample Ω F)
  rw [graph,← he,h,← show sample Ω (F * Price.weight D a) =
    sample Ω F * sample Ω (Price.weight D a) from rfl,
    average_induced betaChi o hD (hF.mul hc) hh,average_induced betaChi o hD hc hs]
  rfl

theorem Stack.spin (h : Stack Ω a k R (n+1)) (o : ↥Ω) (hR : 8 ≤ R)
    (ha : 0 ≤ a) (hk : 1 < k) (hF : Continuous F) (hf : DependsOn F (↑(Ω ∩ box R) : Set Site))
    (hG : Continuous G) (hg : DependsOn G (↑(Ω \ box (512*radius R (n+1)-1)) : Set Site)) :
    cov Ω a F G ^ 2 ≤ totalCost k * factor k ^ n *
      Price.mean (Ω ∩ box (8*R)) a (fun σ => |F σ|) ^ 2 *
      Price.mean (Ω \ box (8*radius R (n+1))) a (fun σ => |G σ|) ^ 2 := by
  have hu := h.bound o hR ha hk (continuous_sample hF)
    ((show Pressure.Supported _ _ from sample_depends Finset.inter_subset_left hf).mono
      (region_mono Finset.inter_subset_right))
    (continuous_sample hG) (sample_depends Finset.sdiff_subset hg)
  have h₁ := hf.mono (Finset.coe_subset.mpr Finset.inter_subset_left)
  have h₂ := hg.mono (Finset.coe_subset.mpr Finset.sdiff_subset)
  have h₃ : DependsOn (F*G) (Ω : Set Site) := fun _ _ he => congrArg₂ (· * ·) (h₁ he) (h₂ he)
  have h₄ : DependsOn (fun σ => |F σ|) (↑(Ω ∩ box (8*R)) : Set Site) := fun _ _ he =>
    congrArg abs ((hf.mono (Finset.coe_subset.mpr
      (Finset.inter_subset_inter (Finset.Subset.refl _) (Critical.Cut.box_subset (by omega))))) he)
  have h₅ : DependsOn (fun σ => |G σ|) (↑(Ω \ box (8*radius R (n+1))) : Set Site) := fun _ _ he =>
    congrArg abs ((hg.mono (Finset.coe_subset.mpr
      (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Critical.Cut.box_subset (by omega))))) he)
  rw [cov,← average_graph o (Finset.Subset.refl _) a (hF.mul hG) h₃,
    ← average_graph o (Finset.Subset.refl _) a hF h₁,← average_graph o (Finset.Subset.refl _) a hG h₂,
    ← average_graph o Finset.inter_subset_left a hF.abs h₄,
    ← average_graph o Finset.sdiff_subset a hG.abs h₅]
  exact hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Shield
end
