module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Delete.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Separated
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Update
import Mathlib.Tactic.Linarith

/-! The deletion mass in the smaller free cube is controlled by the
infinite-state mass. Compare the positive restoration observable in
the two graphs after removing the same inner bonds. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Stress.Fixed.Construction.WallGate.Door (mass tilt)
open Stress.Fixed.Shell.Joint (Positive)
open XY.Current (internalBonds internal_mono mem_internal)
open scoped Topology

private theorem restore_average {Ω V : Finset Site} {D : Finset LatticeBond}
    (o : ↥Ω) (hV : V ⊆ Ω) (hD : D ⊆ internalBonds V) :
    Twist.average (Tube.weight betaChi o (internalBonds V \ D)) (Tube.weight betaChi o D) =
      (mass (Door.law V) D)⁻¹ := by
  let W := Tube.weight betaChi o (internalBonds V)
  let G := sample Ω (tilt D)
  have hD' := hD.trans (internal_mono hV)
  have hW : Positive W := ⟨Twist.continuous_graphWeight _ _ _, Twist.graphWeight_pos _ _ _⟩
  have hG : Positive G :=
    ⟨continuous_sample (Door.continuous_tilt D), fun z => Door.tilt_pos ..⟩
  have ht (z : ↥Ω → Circle) : Tube.weight betaChi o (internalBonds V \ D) z = G z * W z := by
    dsimp only [G,W]
    rw [← Door.weight_sdiff o hD, ← mul_assoc, Door.sample_tilt o hD', one_mul]
  have hinv (z : ↥Ω → Circle) : (G z)⁻¹ = Tube.weight betaChi o D z := by
    apply mul_left_cancel₀ (hG.pos z).ne'
    rw [mul_inv_cancel₀ (hG.pos z).ne']
    exact (Door.sample_tilt o hD' z).symm
  have hmean : Twist.average W G = mass (Door.law V) D := by
    unfold W G mass
    rw [Tube.weight_internal]
    exact average_induced betaChi o hV (Door.continuous_tilt D)
      (Door.tilt_depends fun _ h => mem_internal.mp (hD h))
  rw [← funext hinv, Shell.Delete.inverse_tilt hW ht hG, hmean]

private theorem finite_mass {s N : ℕ} {I : Finset Site} {C : ℝ} (hs : 0 < s)
    (hN : 4*s ≤ N) (hI : neighborhood I ⊆ box s)
    (hC : Angle.UniformCross (box N) (box N \ box (4*s-1)) (box s) C) :
    mass (freeCube s) (incidentBonds I) ≤
      Real.exp (2*C) * mass (Door.law (box N)) (incidentBonds I) := by
  let Ω := box N
  let V := box (4*s)
  let A := Ω \ box (4*s-1)
  let D := incidentBonds I
  let o : ↥Ω := ⟨0, origin_mem _⟩
  have hV : V ⊆ Ω := Cut.box_subset hN
  have hD : D ⊆ internalBonds V := by
    intro e he
    have h : neighborhood I ⊆ V := hI.trans (Cut.box_subset (by omega))
    exact mem_internal.mpr ⟨h (endpoints_mem he).1, h (endpoints_mem he).2⟩
  have hD' := hD.trans (internal_mono hV)
  have hsome : internalBonds V \ D ⊆ internalBonds Ω \ D :=
    Finset.sdiff_subset_sdiff (internal_mono hV) (Finset.Subset.refl _)
  have haw : Disjoint A (box s) :=
    Finset.sdiff_disjoint.mono_right (Cut.box_subset (by omega))
  have hends (e : LatticeBond) (he : e ∈ (internalBonds Ω \ D) \ (internalBonds V \ D)) :
      e.1 ∈ A ∧ target e ∈ A := by
    obtain ⟨he',heV⟩ := Finset.mem_sdiff.mp he
    obtain ⟨heΩ,heD⟩ := Finset.mem_sdiff.mp he'
    have hm := mem_internal.mp heΩ
    have hb : neighborhood (box (4*s-1)) ⊆ V :=
      (Activation.neighborhood_box _).trans (Cut.box_subset (by omega))
    have hn : e ∉ incidentBonds (box (4*s-1)) := fun hi =>
      heV (Finset.mem_sdiff.mpr
        ⟨mem_internal.mpr ⟨hb (endpoints_mem hi).1,hb (endpoints_mem hi).2⟩,heD⟩)
    exact ⟨Finset.mem_sdiff.mpr ⟨hm.1,fun hi => hn (mem_incident.mpr (Or.inl hi))⟩,
      Finset.mem_sdiff.mpr ⟨hm.2,fun hi => hn (mem_incident.mpr (Or.inr hi))⟩⟩
  have h := Door.average_compare (F := Tube.weight betaChi o D)
    o hsome Finset.sdiff_subset hends haw hC
    (Twist.continuous_graphWeight _ _ _) (fun _ => (Twist.graphWeight_pos _ _ _ _).le)
    (Door.weight_depends o hD' fun _ he => ⟨hI (endpoints_mem he).1,hI (endpoints_mem he).2⟩)
  rw [restore_average o (Finset.Subset.refl Ω) hD', restore_average o hV hD] at h
  rw [inv_eq_one_div, inv_eq_one_div, mul_one_div,
    div_le_div_iff₀ (Door.mass_pos ..) (Door.mass_pos ..), one_mul] at h
  exact h

theorem mass_bound {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C > (0 : ℝ), ∀ s : ℕ, 5 ≤ s → ∀ I : Finset Site, neighborhood I ⊆ box s →
      mass (freeCube s) (incidentBonds I) ≤ C * mass ν (incidentBonds I) := by
  obtain ⟨C,hC,hcross⟩ := Angle.uniformCross_ratio ht (a := 1) zero_le_one
  refine ⟨Real.exp (2*C),Real.exp_pos _,fun s hs I hI => ?_⟩
  have hν' := (isFreeBoundaryState_iff_tendsto _ _ (fun _ => exterior 0)).mp hν
  have hm := ((Door.continuous_mass (incidentBonds I)).tendsto ν).comp hν'
  refine ge_of_tendsto (hm.const_mul (Real.exp (2*C))) ?_
  filter_upwards [eventually_ge_atTop (4*s)] with N hN
  apply finite_mass (by omega : 0 < s) hN hI
  apply Angle.uniformCross_swap
  refine hcross s (by exact_mod_cast hs) 0 _ _ _ ?_ ?_
  · intro x hx
    simpa only [sub_zero,one_mul] using mem_box_norm.mp hx
  · intro x hx y hy
    have hs' : (5 : ℝ) ≤ s := by exact_mod_cast hs
    have hy' := lt_of_not_ge (mt mem_box_norm.mpr (Finset.mem_sdiff.mp hy).2)
    rw [Nat.cast_sub (by omega : 1 ≤ 4*s)] at hy'
    push_cast at hy'
    have h := norm_sub_norm_le y x
    linarith only [hy', h, mem_box_norm.mp hx, hs']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside
end
