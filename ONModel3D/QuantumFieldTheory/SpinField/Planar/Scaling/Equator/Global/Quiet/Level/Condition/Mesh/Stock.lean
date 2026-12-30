module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Stock
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.FreeTranslation

/-! Supply each shell pair at the required integer multiple of a
moving width. After the mesh has been chosen the large-volume
threshold works simultaneously for any fixed finite set of centers. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Mesh

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Stress.Fixed.Gap
open Sphere.Barrier.Shell (Stock Supply)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {m : ℕ → ℕ} {δ : ℕ → ℝ}
    {K ε : ℝ} {q : ℕ}

theorem stock (hν : IsFreeBoundaryState betaChi ν) (hq : 0 < q) (hK : 0 < K)
    (hm : Tendsto m atTop atTop)
    (hb : ∀ᶠ j in atTop, K * (Report.unit ν (m j))⁻¹ ≤ q * δ j)
    (hg : ∀ r : ℕ, q ≤ r → ∀ᶠ j in atTop, Profile.Good ν ε K (r*m j))
    (n : ℕ) :
    ∀ᶠ j in atTop, ∀ V : Finset Site, ∀ᶠ Λ : Finset Site in atTop, ∀ x ∈ V,
      Stock ν K (1+ε) (δ j) (move (-x) Λ) (q*m j) n := by
  have hs (r : ℕ) (hr : q ≤ r) : ∀ᶠ j in atTop, ∀ᶠ Λ : Finset Site in atTop,
      Supply ν K (1+ε) (δ j) Λ (r*m j) := by
    filter_upwards [hg r hr,hb,hm.eventually_gt_atTop 0] with j hj hk hj'
    obtain ⟨w,hw,ha⟩ := hj
    filter_upwards [eventually_ge_atTop (Pressure.volume (r*m j))] with Λ hΛ
    exact ⟨hΛ,w,⟨hw,ha⟩,fun x => (hw.2.2 x).trans
      (Profile.ceiling_le hν hj' hK hq hk (Nat.mul_le_mul_right _ hr))⟩
  have hn (k : ℕ) : ∀ r : ℕ, q ≤ r → ∀ᶠ j in atTop, ∀ᶠ Λ : Finset Site in atTop,
      Stock ν K (1+ε) (δ j) Λ (r*m j) k := by
    induction k with
    | zero => exact fun _ _ => .of_forall fun _ => .of_forall fun _ => trivial
    | succ k ih =>
      intro r hr
      have h₁ : r ≤ 64*r := Nat.le_mul_of_pos_left _ (by decide)
      have h₂ : r ≤ 1024*r := Nat.le_mul_of_pos_left _ (by decide)
      filter_upwards [hs r hr,hs (64*r) (hr.trans h₁),ih (1024*r) (hr.trans h₂)]
        with j ha hb hc
      filter_upwards [ha,hb,hc] with Λ h₁ h₂ h₃
      simpa only [Stock,Nat.mul_assoc] using And.intro h₁ (And.intro h₂ h₃)
  filter_upwards [hn n q le_rfl] with j hj V
  refine (eventually_all_finset V).mpr fun x _ => ?_
  have ht : Tendsto (fun Λ : Finset Site => move (-x) Λ) atTop atTop :=
    tendsto_atTop.mpr (PhaseDiagram.XY.eventually_subset_move
      (Ω := fun Λ => Λ) (fun _ => eventually_ge_atTop _) (-x))
  exact ht.eventually hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Mesh
end
