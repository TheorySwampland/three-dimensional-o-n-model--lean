module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Limit
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry

/-!
# Exterior law after cutting the bonds at a cube

The law on the outside is a weak subsequential limit of free volumes
with a hole. A common subsequence works for all bounded Borel tests.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist MeasureTheory Filter NonGaussian
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r m : ℕ} {C A : ℝ}

theorem outside_inside (r m : ℕ) :
    neighborhood ((box m \ box r) \ cubeWall (r + 1)) ∩ box m ⊆ box m \ box r := by
  let V := (box m \ box r) \ cubeWall (r + 1)
  have sep {u : Site} (hu : u ∈ V) (hv : u ∈ box (r + 1)) : False := by
    obtain ⟨ha, hb⟩ := Finset.mem_sdiff.mp hu
    apply hb
    simpa only [cubeWall, Nat.add_sub_cancel] using
      Finset.mem_sdiff.mpr ⟨hv, (Finset.mem_sdiff.mp ha).2⟩
  have hi {e : LatticeBond} (he : e ∈ incidentBonds V) (he' : e ∈ incidentBonds (box r)) :
      False := by
    rcases mem_incident.mp he with h | h
    · exact sep h (Critical.Activation.neighborhood_box r (endpoints_mem he').1)
    · exact sep h (Critical.Activation.neighborhood_box r (endpoints_mem he').2)
  intro x hx
  obtain ⟨hx, hm⟩ := Finset.mem_inter.mp hx
  refine Finset.mem_sdiff.mpr ⟨hm, fun h => ?_⟩
  rcases Finset.mem_union.mp hx with hv | he
  · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).2 h
  rcases Finset.mem_union.mp he with he | he
  · obtain ⟨e, he₀, rfl⟩ := Finset.mem_image.mp he
    exact hi he₀ (mem_incident.mpr (.inl h))
  · obtain ⟨e, he₀, rfl⟩ := Finset.mem_image.mp he
    exact hi he₀ (mem_incident.mpr (.inr h))

private def shell (r m : ℕ) : Bool → Finset Site :=
  fun b => if b then box (4 * r) else box m \ box (4 * r)

private def face (r m : ℕ) : Bool → Finset Site :=
  fun b => if b then box r else box m \ box (8 * r)

private def rim (r : ℕ) : Bool → Finset Site :=
  fun b => if b then cubeWall (4 * r) else cubeWall (4 * r + 1)

private theorem shells (hr : 0 < r) (hm : 8 * r ≤ m) :
    Family (box m) (shell r m) (face r m) (rim r) := by
  have hd : Disjoint (box (4 * r)) (box m \ box (4 * r)) :=
    Finset.disjoint_left.mpr fun _ hi hj => (Finset.mem_sdiff.mp hj).2 hi
  constructor
  · rintro (_ | _)
    · exact Finset.sdiff_subset
    · exact Critical.Cut.box_subset (by omega)
  · intro i j h
    cases i <;> cases j
    · exact (h rfl).elim
    · exact hd.symm
    · exact hd
    · exact (h rfl).elim
  · rintro (_ | _)
    · exact Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Critical.Cut.box_subset (by omega))
    · exact Critical.Cut.box_subset (by omega)
  · rintro (_ | _)
    · change cubeWall (4 * r + 1) ⊆ box m \ box (4 * r)
      rw [cubeWall, Nat.add_sub_cancel]
      exact Finset.sdiff_subset_sdiff (Critical.Cut.box_subset (by omega)) (Finset.Subset.refl _)
    · exact Finset.sdiff_subset
  · rintro (_ | _)
    · exact Finset.disjoint_left.mpr fun _ h₁ h₂ =>
        (Finset.mem_sdiff.mp h₁).2 (Critical.Cut.box_subset (by omega) (Finset.mem_sdiff.mp h₂).1)
    · exact cube_disjoint hr
  · rintro (_ | _)
    · exact outside_inside _ _
    · exact Finset.inter_subset_left.trans (cube_inside (by omega))

private theorem centered (hν : IsFreeBoundaryState betaChi ν)
    (hr : 0 < r) (hC : 0 < C) (hA : 0 < A)
    (hc : Cost betaChi (box (4 * r)) (box r) (cubeWall (4 * r)) C)
    (ha : ∀ m : ℕ, 8 * r ≤ m →
      Cost betaChi (box m \ box (4 * r)) (box m \ box (8 * r)) (cubeWall (4 * r + 1)) A)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {out : ProbabilityMeasure (SpinConfiguration 2)}
    (ho : Tendsto (fun j => volumeLaw betaChi (box (φ j) \ box (4 * r)) 0 (exterior 0))
      atTop (𝓝 out))
    {F H : Observable} (hf : IsBoundedObservable F) (hs : DependsOn F (cubeWall r : Set Site))
    (hh : IsBoundedObservable H) (ht : DependsOn H {u | u ∉ box (8 * r)}) :
    (∫ σ, |F σ| * |H σ| ∂ν.toMeasure) ≤
      C * A * (∫ σ, |F σ| ∂(freeCube r).toMeasure) * ∫ σ, |H σ| ∂out.toMeasure := by
  let μ := fun b : Bool => if b then freeCube r else out
  let X := fun b : Bool => if b then F else H
  let B := fun b : Bool => if b then C else A
  let S := fun b : Bool => if b then (box r : Set Site) else {u | u ∉ box (8 * r)}
  have hν' := ((isFreeBoundaryState_iff_tendsto _ _ (fun _ => exterior 0)).mp hν).comp
    hφ.tendsto_atTop
  have hμ (b : Bool) :
      Tendsto (fun j => volumeLaw betaChi (shell r (φ j) b) 0 (exterior 0)) atTop (𝓝 (μ b)) := by
    cases b
    · exact ho
    · exact tendsto_const_nhds
  have hs' : ∀ᶠ j in atTop, ∀ b, S b ∩ ↑(box (φ j)) ⊆ (face r (φ j) b : Set Site) := by
    refine Eventually.of_forall fun j b u hu => ?_
    cases b
    · exact Finset.mem_sdiff.mpr ⟨hu.2, hu.1⟩
    · exact hu.1
  have hX (b : Bool) : IsBoundedObservable (X b) := by
    cases b
    · exact hh
    · exact hf
  have hl (b : Bool) : DependsOn (X b) (S b) := by
    cases b
    · exact ht
    · exact hs.mono (Finset.coe_subset.mpr Finset.sdiff_subset)
  have hB (b : Bool) : 0 < B b := by cases b <;> simp [B, hA, hC]
  have hφ' := hφ.tendsto_atTop.eventually (eventually_ge_atTop (8 * r))
  have hcost : ∀ᶠ j in atTop, ∀ b,
      Cost betaChi (shell r (φ j) b) (face r (φ j) b) (rim r b) (B b) := by
    filter_upwards [hφ'] with j hj b
    cases b
    · exact ha _ hj
    · exact hc
  have he := limit_estimate (Ω := fun j => box (φ j)) (D := fun j => shell r (φ j))
    (S := fun j => face r (φ j)) (T := fun _ => rim r)
    NonGaussian.Threshold.betaChi_pos.le (fun _ => ⟨0, origin_mem _⟩) hB hν' hμ
    (hφ'.mono fun _ hj => shells hr hj) hs' hcost hX hl
  rw [mul_assoc (C * A)]
  simp only [Fintype.prod_bool] at he
  exact he

private theorem free_move (x : Site) (D : Finset Site) :
    StatisticalMechanics.translate (-x) (volumeLaw betaChi D 0 (exterior (N := 2) 0)) =
      volumeLaw betaChi (move x D) 0 (exterior 0) := by
  have h := XY.translate_free_volume (N := 2) betaChi x D (exterior 0)
  rw [show shift x (exterior (N := 2) 0) = exterior 0 from rfl] at h
  rw [← h, translate_add, add_neg_cancel, translate_zero]

theorem exterior_bound (hν : IsFreeBoundaryState betaChi ν)
    (hr : 0 < r) (hC : 0 < C) (hA : 0 < A)
    (hc : Cost betaChi (box (4 * r)) (box r) (cubeWall (4 * r)) C)
    (ha : ∀ m : ℕ, 8 * r ≤ m →
      Cost betaChi (box m \ box (4 * r)) (box m \ box (8 * r)) (cubeWall (4 * r + 1)) A)
    (x : Site) :
    ∃ out : ProbabilityMeasure (SpinConfiguration 2), ExteriorWallBound ν out x r (C * A) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun j => volumeLaw betaChi (move x (box (φ j) \ box (4 * r))) 0 (exterior 0))
          atTop (𝓝 out) := by
  obtain ⟨μ, φ, hφ, hμ⟩ := CompactSpace.tendsto_subseq
    (fun m => volumeLaw betaChi (box m \ box (4 * r)) 0 (exterior (N := 2) 0))
  refine ⟨StatisticalMechanics.translate (-x) μ, ?_, φ, hφ, ?_⟩
  · intro F H hf hs hh ht
    have hh' : IsBoundedObservable (fun σ => H (shift (-x) σ)) := by
      obtain ⟨h, M, hM⟩ := hh
      exact ⟨h.comp (continuous_shift _).measurable, M, fun _ => hM _⟩
    have ht' : DependsOn (fun σ => H (shift (-x) σ)) {u | u ∉ box (8 * r)} := by
      intro σ τ he
      refine ht fun u hu => he _ ?_
      simpa only [Set.mem_ofPred_eq, sub_eq_neg_add] using hu
    have hp := (NonGaussian.Threshold.state_of_free hν).stationary x
    have he := integral_map hp.aemeasurable (hf.1.abs.mul hh'.1.abs).aestronglyMeasurable
    rw [hp.map_eq] at he
    change (∫ σ, |F σ| * |H (shift (-x) σ)| ∂ν.toMeasure) =
      ∫ σ, |F (shift x σ)| * |H (shift (-x) (shift x σ))| ∂ν.toMeasure at he
    have hinv (σ : SpinConfiguration 2) : shift (-x) (shift x σ) = σ := by
      funext u
      simp [shift, ← add_assoc]
    simp only [hinv] at he
    rw [StatisticalMechanics.translate, ProbabilityMeasure.toMeasure_map,
      integral_map (continuous_shift _).measurable.aemeasurable hh.1.abs.aestronglyMeasurable]
    exact he.symm.trans_le (centered hν hr hC hA hc ha hφ hμ hf hs hh' ht')
  · exact (((continuous_translate (-x)).tendsto μ).comp hμ).congr
      (fun _ => free_move x _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate
end
