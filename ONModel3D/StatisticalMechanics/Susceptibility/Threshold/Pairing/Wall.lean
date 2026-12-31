module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing.Radius
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Step.Wall

/-! Separate the wall of the close pair from that of the second magnetic leg.
Each prediction is measured in its own centred free cube before being
transferred to the common law of the two readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing

open Filter Direction Determinant PhaseDiagram
open Synchronous (Reading E)
open Step (Test Observer Reference wall spin spin_move spin_zero Fits)
open Line (moveBy)
open Decay.Tensor (corner)
open QuantumFieldTheory.SpinField
open Planar.Scaling.Thermal.Heated.Rigid.Truncate (high high_nonneg)
open Critical.Cut (box_subset)

variable {β C K : ℝ} {N J B n p : ℕ} {F : Frame} {x z : Point} {μ : Law}
    {L : Test} {X : Reading}

private theorem in_wall (h : DependsOn X (box (N/J-1) : Set Site)) (hF : F.site = corner N)
    (hx : ‖x‖ + 6 ≤ B) (hJ : 1 ≤ J) (hN : J ≤ N) :
    Fits (box (B*N)) (wall (F.site x) (N/J)) (moveBy (F.site x) X) := by
  rw [hF]
  refine ⟨?_, Grid.interior_inside (by linarith only [hx] : ‖x‖ + 4 ≤ B) hJ hN⟩
  intro σ τ he
  exact h fun t ht => he _ ((mem_move _ _).mpr ht)

theorem estimate (hF : F.site = corner N) (hJ : 1 ≤ J) (hN : J ≤ N)
    (hx : ‖x‖ + 6 ≤ B) (hz : ‖z‖ + 6 ≤ B) (hxz : 8 / (J:ℝ) < dist x z)
    (hc : Moment.Control β n K) (hr : n ≤ N/J) (hp : 1 ≤ p)
    (hf : Reference β (box (B*N)) μ) (h : Observer β (box (B*N)) L μ p C)
    (hs : DependsOn X (box (N/J-1) : Set Site)) (k : Fin 2) :
    |L (moveBy (F.site x) X * magnetic F z k)| ≤
      C * (K * high β (4*p) X (N/J) * (K * high β (4*p) (spin F.a k) (N/J))) := by
  have h₁ := in_wall hs hF hx hJ hN
  have h₂ := in_wall ((spin_zero F.a k).mono (Finset.coe_subset.mpr
    (box_subset (Nat.zero_le (N/J-1))))) hF hz hJ hN
  have hd : Disjoint (neighborhood (wall (F.site x) (N/J))) (neighborhood (wall (F.site z) (N/J))) := by
    rw [hF]
    exact Grid.disjoint_neighborhood hJ hN hxz
  rw [← spin_move]
  refine (h.pair_le h₁ h₂ hd).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul ?_ ?_ ENNReal.toReal_nonneg
      (mul_nonneg (zero_le_one.trans hc.cost) (high_nonneg ..))) h.nonneg)
  · exact hf.price hc hr (by rw [hF]; exact Grid.reference_inside hx hJ (hJ.trans hN))
      (by omega) (hs.mono (Finset.coe_subset.mpr (box_subset (Nat.sub_le ..))))
  · exact hf.price hc hr (by rw [hF]; exact Grid.reference_inside hz hJ (hJ.trans hN))
      (by omega) ((spin_zero F.a k).mono (Finset.coe_subset.mpr (box_subset (Nat.zero_le _))))

/-- Either the ordinary mean or the far response. The moment order may
depend on the size of the entire observation region. -/
def Testable (β : ℝ) (N : ℕ → ℕ) (T : ℕ → Test) : Prop :=
  ∀ᶠ B : ℕ in atTop, ∃ (p : ℕ) (C : ℝ), 64 ≤ p ∧ 0 ≤ C ∧
    ∀ᶠ i in atTop, ∃ μ, Reference β (box (B*N i)) μ ∧ Observer β (box (B*N i)) (T i) μ p C

theorem ordinary (β : ℝ) (N : ℕ → ℕ) : Testable β N (fun _ => E (XY.freeState β)) :=
  .of_forall fun _ => ⟨64,1,le_rfl,zero_le_one,.of_forall fun _ =>
    ⟨_,.inl rfl,Step.ordinary β _ (by decide) le_rfl⟩⟩

theorem remote {F : ℕ → Frame} {N : ℕ → ℕ} (h : Remote β F N) :
    Testable β N (fun i => functional (F i) β) := by
  filter_upwards [h.bound] with B hB
  obtain ⟨p,C,hp,hC,hb⟩ := hB
  refine ⟨p,C,hp,hC,?_⟩
  filter_upwards [hb,h.outside B] with i hi hY
  obtain ⟨Λ,hΛ,hL⟩ := hi
  exact ⟨_,.inr ⟨Λ,hΛ,rfl⟩, Step.remote hY hC hL⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing
end
