module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.Recovery
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Lattice
public import NonzeroQFT.JointMeasureRiemann
public import NonzeroQFT.MomentBound

/-! # The continuum second moment from a lattice estimate -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union.Boundary.Integral

open MeasureTheory Filter
open Critical Scaling QFTInfra.Foundation
open scoped Topology

variable {a : ℕ → Spacing}

open ConstructiveQFT.Model.Ising3D.ScalingLimit (tendsto_joint_latticeRiemannSum)

/-- The only cell volume in a single-point test is the third power of the spacing. -/
theorem riemann (ha : Vanishing a) {g : Point 2 → ℝ} (hg : Continuous g)
    (hc : HasCompactSupport g) :
    Tendsto (fun i => ∑' x : Site, (a i).val ^ 3 * g (location (a i) x))
      atTop (𝓝 (∫ x, g x)) := by
  let e := Homeomorph.piUnique (fun _ : Fin 1 => Point 2)
  have hi : (∫ u, g (e u)) = ∫ x, g x :=
    (volume_preserving_piUnique (fun _ : Fin 1 => Point 2)).integral_comp' g
  have h := tendsto_joint_latticeRiemannSum (a := fun i => (a i).val)
    ⟨fun i => (a i).property,ha⟩ (hg.comp e.continuous) (hc.comp_homeomorph e)
  rw [← hi]
  refine h.congr' (.of_forall fun i => ?_)
  exact (Equiv.piUnique (fun _ : Fin 1 => Site)).tsum_eq
    (fun x => (a i).val ^ 3 * g (location (a i) x))

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2}

/-- A compactly supported test obeys the same bound in every weak limit,
even if the lattice estimate is known only for sufficiently fine meshes. -/
theorem limit (hS : IsRawField S) (ha : Vanishing a)
    (h : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ)) {f : SpinTest 2}
    (hc : HasCompactSupport ⇑f) {C : ℝ} (hC : 0 < C)
    (he : ∀ᶠ i in atTop, (∫ σ, (((z (a i)).val • S (a i) σ) f)^2 ∂ν.toMeasure) ≤
      C * ∑' x : Site, (a i).val^3 * ‖f (location (a i) x)‖^2) :
    Integrable (fun ω : Field 2 => (ω f)^2) μ.toMeasure ∧
      (∫ ω : Field 2, (ω f)^2 ∂μ.toMeasure) ≤ C * ∫ x, ‖f x‖^2 := by
  have hs : HasCompactSupport (fun x => ‖f x‖^2) :=
    hc.norm.comp_left (g := fun t : ℝ => t^2) (by simp)
  have ht := (riemann ha (f.continuous.norm.pow 2) hs).const_mul C
  have hu : Continuous (fun ω : Field 2 => ω f) := continuous_eval_const f
  have hb (B : ℝ) (hB : C * (∫ x, ‖f x‖^2) < B) :
      Integrable (fun ω : Field 2 => (ω f)^2) μ.toMeasure ∧
      (∫ ω : Field 2, (ω f)^2 ∂μ.toMeasure) ≤ B := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp (he.and (ht.eventually_le_const hB))
    refine NonzeroQFT.integrable_sq_and_integral_le_of_tendsto
      (h.comp (tendsto_add_atTop_nat N)) hu
      (fun j => (lattice_scaled hS z).integrable ν (a (j+N)) (hu.pow 2)) ?_
    intro j
    obtain ⟨h₁,h₂⟩ := hN (j+N) (Nat.le_add_left _ _)
    exact (integral_map (lattice_scaled hS z (a (j+N))).1.aemeasurable
      (hu.pow 2).aestronglyMeasurable).trans_le (h₁.trans h₂)
  exact ⟨(hb _ (lt_add_of_pos_right _ hC)).1,
    le_of_forall_gt_imp_ge_of_dense fun B hB => (hb B hB).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union.Boundary.Integral
end
