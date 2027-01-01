module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Transfer.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Transfer.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.World

/-! The complete physical annulus controls the true wall uniformly for every observable bounded independently on each report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Transfer

open Critical Filter MeasureTheory ProbabilityTheory NonGaussian StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Recovery.Letter (Sensor)
open Recovery.Layer.Band (domain)
open scoped Topology Classical
open Real

theorem ring {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ K n₀ : ℕ, 0 < K ∧ ∀ᶠ j : ℕ in atTop,
      ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
        {L H : ℕ} (P : Sensor A 0 L) (u o : Site) {r n : ℕ},
      j^K ≤ H → P.Small H (domain H) δ → n₀ ≤ n → r ≤ n →
      ∀ X, Interior (Survey.position u H) ν P o X r →
        (∑ i, wallReading ν (residual (Survey.position u H) P o X i) r) ≤ exp (-((j:ℝ)^2)) ∧
        (∑ i, wallReading (freeCube n) (residual (Survey.position u H) P o X i) r) ≤
          exp (-((j:ℝ)^2)) := by
  obtain ⟨δ,C,c,hδ,hC,hc,ha⟩ := annulus ν hν
  obtain ⟨K,n₀,hK⟩ := reverse hν
  let M := max K 1
  have ht : Tendsto (fun j : ℕ => (j:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  refine ⟨δ,hδ,2*M+1,n₀,Nat.succ_pos _,?_⟩
  filter_upwards [ht.eventually hK,allowance M hC hc,ht.eventually (eventually_ge_atTop 1)]
    with j hj h₁ h₂ A _ _ _ L H P u o r n hH hp hn hr X hx
  have hmn : H/2 ≤ H := Nat.div_le_self H 2
  have hwall := (hx.wall hmn hν (ha P hmn hp)).trans (h₁ H hH)
  refine ⟨hwall.trans (exp_le_exp.mpr (neg_le_neg (le_self_pow₀ h₂
    (by unfold M; omega : M ≠ 0)))),?_⟩
  exact hj hn hx.positive hr _ hx.measurable (hx.locality hmn)
    (placed_bound _ P o hx.test) (hwall.trans (exp_le_exp.mpr (neg_le_neg
      (pow_le_pow_right₀ h₂ (le_max_left K 1)))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Transfer
end
