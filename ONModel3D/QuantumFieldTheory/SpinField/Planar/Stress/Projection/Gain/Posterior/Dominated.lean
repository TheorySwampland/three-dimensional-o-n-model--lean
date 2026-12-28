module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Trim.Definition

/-!
# Simultaneous domination of tests on the same wall

A bound against every nonnegative test on the wall is stable under
finite maxima. The comparison measure can be the law with the inner
cube deleted. No integrability of the reverse likelihood is required.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Posterior

open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal


open QFTInfra.LatticeMaximalCorrelation (shift)
open StatisticalMechanics (move mem_move)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s k : ℕ}
  {X Y H : Observable} {A B C K p : ℝ}


open WallGate (outside)

structure OnWall (s : ℕ) (X : Observable) : Prop where
  bounded : IsBoundedObservable X
  depends : DependsOn X (cubeWall s : Set Site)
  nonneg : ∀ ω, 0 ≤ X ω

structure Dominated (r s : ℕ) (K : ℝ) (X : Observable) extends OnWall s X where
  bound : ∀ H, OnWall s H →
    (∫ ω, X ω * H ω ∂(freeCube s).toMeasure) ≤ K * ∫ ω, H ω ∂(outside r s).toMeasure

theorem OnWall.one (s : ℕ) : OnWall s 1 :=
  ⟨.of_continuous continuous_const, fun _ _ _ => rfl, fun _ => zero_le_one⟩

theorem OnWall.zero (s : ℕ) : OnWall s 0 :=
  ⟨.of_continuous continuous_const, fun _ _ _ => rfl, fun _ => le_rfl⟩

theorem OnWall.piece {F G : Observable} (hX : OnWall s X) (hY : OnWall s Y)
    (hF : OnWall s F) (hG : OnWall s G) :
    OnWall s (fun ω => if X ω ≤ Y ω then F ω else G ω) := by
  obtain ⟨C,hC⟩ := hF.bounded.2
  obtain ⟨B,hB⟩ := hG.bounded.2
  refine ⟨⟨Measurable.ite (measurableSet_le hX.bounded.1 hY.bounded.1)
    hF.bounded.1 hG.bounded.1, max C B, fun ω => ?_⟩, ?_, fun ω => ?_⟩
  · dsimp only
    split
    · exact (hC _).trans (le_max_left _ _)
    · exact (hB _).trans (le_max_right _ _)
  · intro σ τ e
    dsimp only
    rw [hX.depends e, hY.depends e, hF.depends e, hG.depends e]
  · split
    · exact hF.nonneg _
    · exact hG.nonneg _

theorem Dominated.integral (h : Dominated r s K X) :
    (∫ ω, X ω ∂(freeCube s).toMeasure) ≤ K := by
  simpa using h.bound _ (OnWall.one _)

theorem Dominated.combine (h : Dominated r s K X) (g : Dominated r s K Y) :
    Dominated r s K (fun ω => max (X ω) (Y ω)) := by
  have h₀ {F G : Observable} := h.toOnWall.piece (F := F) (G := G) g.toOnWall
  have hm : (fun ω => max (X ω) (Y ω)) = fun ω => if X ω ≤ Y ω then Y ω else X ω :=
    funext fun _ => max_def _ _
  rw [hm]
  refine ⟨h₀ g.toOnWall h.toOnWall, fun H hH => ?_⟩
  let L : Observable := fun ω => if X ω ≤ Y ω then 0 else H ω
  let R : Observable := fun ω => if X ω ≤ Y ω then H ω else 0
  have hL : OnWall s L := h₀ (OnWall.zero _) hH
  have hR : OnWall s R := h₀ hH (OnWall.zero _)
  have h₁ := add_le_add (h.bound L hL) (g.bound R hR)
  rw [← integral_add ((h.bounded.mul hL.bounded).integrable _)
    ((g.bounded.mul hR.bounded).integrable _), ← mul_add,
    ← integral_add (hL.bounded.integrable _) (hR.bounded.integrable _)] at h₁
  have he (ω) : L ω + R ω = H ω := by unfold L R; split <;> simp
  have hf (ω) : X ω * L ω + Y ω * R ω =
      (if X ω ≤ Y ω then Y ω else X ω) * H ω := by unfold L R; split <;> simp
  simp_rw [he,hf] at h₁
  exact h₁

theorem Dominated.collect {ι : Type} [Fintype ι] [Nonempty ι]
    {F : ι → Observable} (h : ∀ i, Dominated r s K (F i)) :
    ∃ Y : Observable, Dominated r s K Y ∧ ∀ i ω, F i ω ≤ Y ω := by
  classical
  let a := Classical.arbitrary ι
  suffices ∀ S : Finset ι, ∃ Y : Observable, Dominated r s K Y ∧ ∀ i ∈ S, ∀ ω, F i ω ≤ Y ω by
    obtain ⟨Z,hZ,hf⟩ := this Finset.univ
    exact ⟨Z,hZ,fun i => hf i (Finset.mem_univ _)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨F a, h a, by simp⟩
  | @insert i S _ ih =>
    obtain ⟨Z,hZ,hf⟩ := ih
    refine ⟨_, (h i).combine hZ, ?_⟩
    intro j hj ω
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact le_max_left _ _
    · exact (hf j hj ω).trans (le_max_right _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Posterior
end
