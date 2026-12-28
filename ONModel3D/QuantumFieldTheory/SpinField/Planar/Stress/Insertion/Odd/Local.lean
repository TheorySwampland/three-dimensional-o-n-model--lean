module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Odd.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Odd.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Target
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Turn

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial.Mirror

/-! Inheriting discrete symmetries from local lattice readings. The test
words are kept at fixed separated positions, and the original scaling
sequence can be arbitrary. -/
open NonGaussian Fixed Fixed.Construction
open Fixed.Construction.ContactGrid
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {m : ℕ} {X : Observable} {c : Part} {Q : Tensor} {k : ℝ}

open Fixed.Construction.Response (mesh mesh_vanishing)

variable {G F : ScalarStressKernel 2 (Fin 2)} {Δ p t : ℝ} {x : Space G Δ}
    {n : ℕ → ℕ} {Z : Gap.Local c n} {y : Config 2 m}

private theorem unbalanced (hν : IsFreeBoundaryState betaChi ν)
    (hX : Admissible c X) (z : Spacing → Spacing) (a : Spacing)
    {l : Fin m → Fin 2} (hl : ¬Balanced l) (w : Fin m → Site) :
    Gap.pairing ν X (spinWord z a l w) = 0 := by
  obtain ⟨j,hj⟩ := not_forall.mp hl
  let b : ℝ := ∏ i, if l i = j then (-1:ℝ) else 1
  let g := Displacement.Report.Projection.turn j
  have hv (σ : SpinConfiguration 2) : spinWord z a l w (g σ) = b * spinWord z a l w σ := by
    unfold spinWord b
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold g
    rw [Displacement.Report.Projection.turn_apply]
    split <;> ring
  have hu (σ : SpinConfiguration 2) : X (g σ) = X σ :=
    hX.2.2.2.1 (Displacement.Fold.reflect j) σ (g σ) (fun _ => rfl)
  have hg : MeasurePreserving g ν.toMeasure ν.toMeasure :=
    (Threshold.reflected hν).2.1 (Displacement.Fold.reflect j)
  have hf := (show IsBoundedObservable X from .of_admissible hX).mul (spinWord_bounded z a l w)
  have hi := integral_map hg.aemeasurable hf.1.aestronglyMeasurable
  rw [hg.map_eq] at hi
  change Gap.pairing ν X (spinWord z a l w) =
    ∫ σ, X (g σ) * spinWord z a l w (g σ) ∂ν.toMeasure at hi
  simp only [hu,hv,mul_left_comm _ b,integral_const_mul] at hi
  apply (mul_eq_zero.mp (show (b-1) * Gap.pairing ν X (spinWord z a l w) = 0 from ?_)).resolve_left
    (sub_ne_zero.mpr hj)
  rw [sub_mul,one_mul,sub_eq_zero]
  exact hi.symm

/-- A local sequence converges at every fixed separated magnetic word. -/
theorem local_limit (hv : Visible G F Δ p c x) (hc : G.IsConformal (fun _ => Δ))
    (hz : Z.Presents ν z F 1) (l : Fin m → Fin 2) (w : ℕ → Fin m → Site)
    (hy : Function.Injective (Gap.withCenter y))
    (hw : Tendsto (fun j => position (mesh (n j)) ∘ w j) atTop (𝓝 y)) :
    Tendsto (fun j => Gap.pairing ν (Z.X j) (spinWord z (mesh (n j)) l (w j)))
      atTop (𝓝 (Gap.target F c l y)) := by
  rw [← one_mul (Gap.target F _ _ _)]
  exact hz.tendsto l w hy hw (hv.smooth hc l hy).continuousAt

private def samples (n : ℕ → ℕ) (y : Config 2 m) (j : ℕ) :=
  Stencil.site (mesh (n j)) ∘ y

private theorem samples_limit (hn : Tendsto n atTop atTop) (y : Config 2 m) :
    Tendsto (fun j => position (mesh (n j)) ∘ samples n y j) atTop (𝓝 y) :=
  Stencil.tendsto_config (mesh_vanishing.comp hn) tendsto_const_nhds

theorem local_unbalanced (hv : Visible G F Δ p c x) (hc : G.IsConformal (fun _ => Δ))
    (hν : IsFreeBoundaryState betaChi ν) (hn : Tendsto n atTop atTop)
    (hz : Z.Presents ν z F 1) {l : Fin m → Fin 2} (hl : ¬Balanced l)
    (hy : Function.Injective (Gap.withCenter y)) : Gap.target F c l y = 0 := by
  refine tendsto_nhds_unique (local_limit hv hc hz l _ hy (samples_limit hn y))
    (tendsto_const_nhds.congr fun j => ?_)
  exact (unbalanced hν (Z.admissible j) _ _ hl _).symm

theorem centered_mulVec (hQ : Q.transpose * Q = 1)
    (hy : Function.Injective (Gap.withCenter y)) :
    Function.Injective (Gap.withCenter (Q.mulVec ∘ y)) := by
  have he : Function.LeftInverse Q.transpose.mulVec Q.mulVec := by
    intro v
    rw [Matrix.mulVec_mulVec,hQ,Matrix.one_mulVec]
  have he' : Gap.withCenter (Q.mulVec ∘ y) = Q.mulVec ∘ Gap.withCenter y := by
    funext i
    cases i using Fin.cases with
    | zero => simp [Gap.withCenter]
    | succ => simp [Gap.withCenter]
  rw [he']
  exact he.injective.comp hy

theorem Character.target (hχ : Character c Q k)
    (hv : Visible G F Δ p c x) (hc : G.IsConformal (fun _ => Δ))
    (hν : IsFreeBoundaryState betaChi ν) (hn : Tendsto n atTop atTop)
    (hz : Z.Presents ν z F 1) (hQ : Q.transpose * Q = 1)
    (l : Fin m → Fin 2) (hy : Function.Injective (Gap.withCenter y)) :
    Gap.target F c l (Q.mulVec ∘ y) = k * Gap.target F c l y := by
  obtain ⟨e,s,hp,he⟩ := hχ.action
  let w (j : ℕ) := signedPermutation e (direction ∘ s) ∘ samples n y j
  have ht := samples_limit hn y
  have hcont : Continuous Q.mulVec := continuous_const.matrix_mulVec continuous_id
  have hw : Tendsto (fun j => position (mesh (n j)) ∘ w j) atTop (𝓝 (Q.mulVec ∘ y)) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    refine ((hcont.tendsto (y i)).comp (tendsto_pi_nhds.mp ht i)).congr fun j => ?_
    exact (hp _ _).symm
  refine tendsto_nhds_unique (local_limit hv hc hz l w (centered_mulVec hQ hy) hw)
    (((local_limit hv hc hz l _ hy ht).const_mul k).congr fun j => ?_)
  exact (character_pairing hν (Z.bounded j) (he _ (Z.admissible j)) hχ.square z _ l _).symm

end Insertion.Radial.Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
