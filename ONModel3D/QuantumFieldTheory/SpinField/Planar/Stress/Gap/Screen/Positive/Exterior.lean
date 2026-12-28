module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Exterior.Reduce
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Exterior.Cost

/-! The magnetized exterior tests a local observable at a bounded multiple of its zero-field prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

open Critical.Cut (box_subset)

private theorem support {L R : ℕ} {y : Site} {t : ℝ} {w : Site → ℝ}
    (hR : 1 ≤ R)
    (hw : ∀ x ∉ Pressure.middle R, w x = 0)
    (hy : move y (box (8*L)) ⊆ Pressure.middle R)
    (hz : ∀ x ∈ move y (box (8*L)), w x = 0) :
    ∀ x ∉ Exterior.far (Pressure.left R) y L, (v R t + w) x = 0 ∧ u R t x = 0 := by
  intro x hx
  by_cases hm : x ∈ move y (box (8*L))
  · have h := hy hm
    have hs : x ∉ Pressure.seam R := fun he => (Finset.mem_sdiff.mp he).2
      (box_subset (by omega : 6*R ≤ 8*R - 1) (Finset.mem_sdiff.mp h).1)
    have hi : x ∉ Pressure.inner R := fun he => (Finset.mem_sdiff.mp h).2
      (box_subset (by omega : R ≤ 2*R) (Finset.mem_inter.mp he).1)
    simp [u, v, hi, hs, hz x hm]
  have h : x ∉ Pressure.left R := fun he => hx (Finset.mem_sdiff.mpr ⟨he,hm⟩)
  have hs : x ∉ Pressure.seam R := by
    intro he
    exact h (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp he).1, fun he' =>
      (Finset.mem_sdiff.mp he).2 (box_subset (by omega : R / 8 ≤ 8*R - 1) he')⟩)

  have hi : x ∉ Pressure.inner R := fun he => h (Finset.mem_inter.mp he).2
  simp [u, v, hi, hs, hw x (fun he => h (Pressure.middle_subset R he))]

theorem exterior_bound (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ R : ℕ, 64 * L ≤ R →
      ∀ (o : ↥(Pressure.volume R)) (t : ℝ), 0 < t → ∀ w : Site → ℝ, 0 ≤ w →
      (∀ x ∉ Pressure.middle R, w x = 0) → ∀ y : Site,
      move y (box (8 * L)) ⊆ Pressure.middle R →
      (∀ x ∈ move y (box (8 * L)), w x = 0) → ∀ X : Observable, Continuous X →
      DependsOn X (box (L-1) : Set Site) →
      |Twist.average (tilt (W o) (v R t + w) (u R t))
        (sample (Pressure.volume R) (fun σ => X (QFTInfra.Lattice.MaximalCorrelation.translate y σ)))| ≤
          C * prediction X L := by
  obtain ⟨C,hC,hc⟩ := cost_inner ht
  obtain ⟨A,hA,ha⟩ := Exterior.outer_cost ht
  obtain ⟨B,hB,hb⟩ := comparison ht
  obtain ⟨N,hN⟩ := eventually_atTop.mp hb
  refine ⟨C*A*B, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 5, eventually_ge_atTop N]
    with L hL hN' R hR o t ht' w hw hs y hy hz X hX hx
  have hp := hN R (by omega) o t ht' w hw hs
  rw [show u R t + v R t + w = v R t + w + u R t by abel] at hp

  exact Exterior.reduce o (Pressure.left_subset R) (by omega : 1 ≤ L)
    (hy.trans (Pressure.middle_subset R))
    (add_nonneg (v_nonneg R ht'.le) hw) (u_nonneg R ht'.le) hp
    (support (by omega : 1 ≤ R) hs hy hz) hC hA (hc L (by omega))
    (ha L hL (Pressure.left R) y) hX hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive
end
