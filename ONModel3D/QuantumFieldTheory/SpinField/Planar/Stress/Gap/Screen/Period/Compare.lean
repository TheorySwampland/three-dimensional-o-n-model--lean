module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Compare.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Compare.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Local.Resample

/-! # A uniform periodic approximation for separated block products -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period.Compare

open Construction Construction.WallGate
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open MeasureTheory Filter NonGaussian
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r s N : ℕ} {C ε : ℝ}
    {X Y F : Observable} {x y : Site}

open Displacement.Report (wall)
open Displacement.Posterior (normMoment normMoment_nonneg)

/-- In a sufficiently large chart one may replace the two-point expectation
by the expectation in the full state. The error is controlled by the second
moments of the two boundary predictions, independently of the suprema of the
original observables. -/
theorem product (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    {B : ℝ} (hε : 0 < ε) (hB : 0 < B) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ (r N : ℕ), 1 ≤ r → K*r ≤ N →
      ∀ {V E : Type} [Fintype V] [Fintype E] {u v : E → V} {φ : Site → V},
      Local.Chart u v φ N → ∀ A : ℝ, 1 ≤ A → ∀ s : ℕ, 2 ≤ s → s ≤ r →
      ∀ x y : Site, x ∈ box r → y ∈ box r → 16*(s:ℝ) < dist x y →
      ∀ X Y : Observable, Continuous X → Continuous Y →
      DependsOn X (box (s-1) : Set Site) → DependsOn Y (box (s-1) : Set Site) →
      normMoment s 2 (wall s X) ≤ B*A^2 → normMoment s 2 (wall s Y) ≤ B*A^2 →
      let F : Observable := fun σ => X (shift x σ) * Y (shift y σ)
      |Twist.average (Twist.graphWeight u v (fun _ => betaChi)) (Local.read φ F) -
        ∫ σ, F σ ∂ν.toMeasure| ≤ ε * A^2 := by
  obtain ⟨C,D,hcost⟩ := two_costs ht
  have hC := hcost.pos
  let η := ε/(C*B)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨M,hM,hq⟩ := square hν ht hη
  refine ⟨8*M,by omega,?_⟩
  intro r N hr hm V E _ _ u v φ hc A _ s hs hsr x y hx hy hd X Y hX hY hlX hlY hX₂ hY₂
  let t := M*(2*r)
  have ht₁ : 2*r ≤ t := Nat.le_mul_of_pos_left _ hM
  have ht₂ : 4*t ≤ N := (show 4*t = 8*M*r by unfold t; ring).le.trans hm
  have hst : 0 < s := by omega
  have hrt := Critical.Cut.box_subset (show r ≤ t by omega)
  have LX := local_of_continuous hX hlX
  have LY := local_of_continuous hY hlY
  have hu := hq (2*r) t N (by omega) le_rfl ht₂ hc _
    (wall_product_continuous x y hX hY hlX hlY) (wall_product_local hst hsr hx hy LX LY)
  have hv := reference_square hcost hs (by omega : 2*s ≤ t) (hrt hx) (hrt hy)
    hd (LX.wall hst) (LY.wall hst)
  have hp := hv.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hX₂ hY₂ (normMoment_nonneg _ _ _) (by positivity)) (sq_nonneg C))
  dsimp only
  rw [hc.walls hst (by omega : r + 4*s ≤ N) hx hy hd hX hY hlX hlY,
    full_walls hν hst hd LX LY]
  apply le_of_sq_le_sq _ (by positivity)
  refine (hu.trans (mul_le_mul_of_nonneg_left hp (sq_nonneg η))).trans_eq ?_
  calc
    _ = (η * (C*B) * A^2)^2 := by ring
    _ = (ε * A^2)^2 := by rw [show η * (C*B) = ε from div_mul_cancel₀ _ (by positivity)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period.Compare
end
