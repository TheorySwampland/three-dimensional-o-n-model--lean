module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Piece.Law

/-! A uniform finite-volume marginal comparison passes to a normalized
cut of the free state, including any fixed prior deletions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse.Piece

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open MeasureTheory Filter NonGaussian WallGate
open scoped Topology

open WallGate.Door StatisticalMechanics.LayerBridge LayerBridge.Twist
open XY.Current (internalBonds)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {D J K : Finset LatticeBond}
  {A B S I : Finset Site} {F G : Observable} {M δ : ℝ}

/-- The finite graph may have arbitrary previous deletions. -/
def Price (K : Finset LatticeBond) (S : Finset Site) (M : ℝ) : Prop :=
  ∀ (Ω : Finset Site) (o : ↥Ω) (G E : Finset LatticeBond), E ⊆ G →
    G ⊆ internalBonds Ω → G \ E ⊆ K → ∀ a,
    marginal (region Ω S) (Tube.weight betaChi o G) a ≤
      M * marginal (region Ω S) (Tube.weight betaChi o E) a

theorem continuous_cut (D : Finset LatticeBond) (hf : Continuous F) :
    Continuous fun ν => cut ν D F := by
  simp only [cut_eq]
  have h := ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_, hf.fun_mul (continuous_tilt D)⟩ : C(SpinConfiguration 2, ℝ))
  exact h.div (continuous_mass D) fun ν => (mass_pos ν D).ne'

private theorem finite_cut {Ω : Finset Site} (o : ↥Ω) (hd : D ⊆ internalBonds Ω)
    (hf : Continuous F) (hs : DependsOn F (Ω : Set Site)) :
    cut (law Ω) D F =
      Twist.average (Tube.weight betaChi o (internalBonds Ω \ D)) (sample Ω F) := by
  rw [cut_eq, integral_cut o hd hf hs, mass_eq o hd,
    div_div_div_cancel_right₀ (Door.total_pos _ _).ne']
  rfl

theorem Price.controls (h : Price K S M) (hν : IsFreeBoundaryState betaChi ν)
    (D : Finset LatticeBond) : Controls ν D K S M := by
  intro F hf hp hs
  have hc (E : Finset LatticeBond) :=
    ((continuous_cut E hf).tendsto ν).comp (tendsto_law hν)
  refine le_of_tendsto_of_tendsto (hc D) ((hc (D ∪ K)).const_mul M) ?_
  filter_upwards [eventually_internal D, eventually_internal K, eventually_subset_box S]
    with n hd hk hu
  let o : ↥(box n) := ⟨0, origin_mem _⟩
  have hv := hs.mono (Finset.coe_subset.mpr hu)
  change cut (law (box n)) D F ≤ M * cut (law (box n)) (D ∪ K) F
  rw [finite_cut o hd hf hv, finite_cut o (Finset.union_subset hd hk) hf hv]
  let G := internalBonds (box n) \ D
  let E := internalBonds (box n) \ (D ∪ K)
  have he : E ⊆ G := Finset.sdiff_subset_sdiff (Finset.Subset.refl _) Finset.subset_union_left
  have hm : G \ E ⊆ K := by
    intro e e'
    simp only [E, G, Finset.mem_sdiff, Finset.mem_union] at e'
    tauto
  have ha (L : Finset LatticeBond) : Continuous (Tube.weight betaChi o L) :=
    continuous_graphWeight _ _ _
  rw [← integral_marginal (ha G) (continuous_sample hf) (sample_depends hu hs),
    ← integral_marginal (ha E) (continuous_sample hf) (sample_depends hu hs)]
  exact compare_integrals (continuous_marginal _ (ha _)) (continuous_marginal _ (ha _))
    (continuous_sample hf) (fun _ => hp _) (h _ o G E he Finset.sdiff_subset hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse.Piece
end
