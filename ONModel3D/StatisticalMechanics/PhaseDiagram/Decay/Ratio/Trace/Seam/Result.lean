module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam.Finite
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam.Torus.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Bulk
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Limit

/-! Every half-integer coordinate plane of a boundary state has seams of growing tori,
plateau/seamfield.md (1). One sequence of measures serves the records of charge one and
of charge two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam

open MeasureTheory MvPolynomial Filter
open QFTInfra.LatticeMaximalCorrelation (Normal)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius)
open scoped ComplexConjugate Topology

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem Halves.nonempty {L : ℕ} {k : Fin 3} {up : Bool} {m : ℤ} {I E : Type} [Fintype I]
    [Fintype E] (H : Halves L k up m I E) : Nonempty I := by
  obtain ⟨x | x, -⟩ := H.bijective.2 0 <;> exact ⟨x⟩

open Classical in
/-- The site of the lower half below a site of the lattice. -/
def Halves.below {L : ℕ} {k : Fin 3} {up : Bool} {m : ℤ} {I E : Type} [Fintype I]
    [Fintype E] (H : Halves L k up m I E) (y : Site) : I :=
  if h : ∃ x, H.lower x = dyadicProjection L y then h.choose else H.nonempty.some

theorem Halves.lower_below {L : ℕ} {k : Fin 3} {up : Bool} {m : ℤ} {I E : Type} [Fintype I]
    [Fintype E] (H : Halves L k up m I E) {y : Site}
    (h : ∃ x, H.lower x = dyadicProjection L y) :
    H.lower (H.below y) = dyadicProjection L y := by
  rw [Halves.below, dite_eq_left h]
  exact h.choose_spec

/-- The letters of a word on one side lie in a box. -/
theorem exists_box {S : Set Site} {W : Word}
    (hW : W ∈ supported ℝ {l : Site × Bool | l.1 ∈ S}) :
    ∃ r : ℕ, ∀ R, r ≤ R → W ∈ supported ℝ {l : Site × Bool | l.1 ∈ S ∩ box R} := by
  refine ⟨W.vars.sup fun l => radius l.1, fun R hR => ?_⟩
  rw [mem_supported] at hW ⊢
  exact fun l hl => ⟨hW hl, Finset.mem_coe.mpr (Product.mem_box.mpr
    ((Finset.le_sup (f := fun l : Site × Bool => radius l.1) (Finset.mem_coe.mp hl)).trans hR))⟩

/-- Every half-integer coordinate plane has seams for charge one and two. -/
theorem exists_seam (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (k : Fin 3) (up : Bool)
    {m : ℤ} (hm : Odd m) :
    ∃ ω, IsSeam i j ν k up m ω ∧ IsSeamPair i j ν k up m ω := by
  let H (L : ℕ) := halves L k up hm
  let ω (L : ℕ) : Measure Table := tables i j (H L).u (H L).v (fun _ => β) (seamWeight β (H L))
    (H L).below (scale N β (H L))
  have hJ (L : ℕ) : ∀ _ : Torus.Edge L k, 0 < β := fun _ => h.pos
  have hN (L : ℕ) : Nonempty (Periodic.Half L k) := (H L).nonempty
  have hglue (F G : Word) (hF : Sided k up m F) (hG : Sided k up m G) :
      Tendsto (fun L => ∫ A, read A F * read A G ∂ω L) atTop
        (𝓝 (reflected i j ν k (height up m) F G)) := by
    obtain ⟨r, hr⟩ := exists_box hF
    obtain ⟨s, hs⟩ := exists_box hG
    have hψ : Continuous fun σ : SpinConfiguration N => (observe i j σ F *
        conj (observe i j (σ ∘ (Normal.axis k).mirror (height up m)) G)).re :=
      Complex.continuous_re.comp ((continuous_observe i j F).mul (Complex.continuous_conj.comp
        ((continuous_observe i j G).comp (continuous_pi fun x => continuous_apply _))))
    refine (Duration.tendsto_observe h hψ).congr' ?_
    filter_upwards [eventually_cover k up m (max r s)] with L hL
    exact (glue_tables hij h.pos.le (H L) (S := side k up m ∩ box (max r s))
      (fun y hy => (H L).lower_below (hL _ _ (H L) y hy)) (hr _ (le_max_left _ _))
      (hs _ (le_max_right _ _))).symm
  refine ⟨ω, ⟨fun r => .of_forall fun L => ?_, fun W _ => .of_forall fun L => ?_,
    fun F G hF hG => hglue F G hF.sided hG.sided⟩,
    ⟨fun L => probability_tables hij, fun r => .of_forall fun L => ?_,
      fun W _ => .of_forall fun L => square_tables hij W, hglue⟩⟩
  · exact record_tables hij (hJ L) (H L).connected (scale_pos N β (H L)) _
  · exact square_tables hij W
  · exact pair_tables hij (hJ L) (H L).connected (scale_pos N β (H L)) _

/-- The seams of net charge one. -/
theorem seam (h : Threshold.BoundaryState β ν) (hij : i ≠ j) : Seam i j ν := fun k up _ hm =>
  let ⟨ω, hω, _⟩ := exists_seam h hij k up hm
  ⟨ω, hω⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam
end
