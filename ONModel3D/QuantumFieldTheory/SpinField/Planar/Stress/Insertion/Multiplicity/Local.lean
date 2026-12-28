module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Rule

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial.Mirror

/-! A local observable in either cubic polarization carries the
trivial magnetic character. The argument uses the orthogonal invariance
of the lattice law before taking the common subsequence. -/
open NonGaussian Fixed Fixed.Construction
open Fixed.Construction.ContactGrid
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {m : ℕ} {X : Observable} {c : Part} {Q : Tensor} {k : ℝ}

open Fixed.Construction.Response (mesh mesh_vanishing)

variable {G F : ScalarStressKernel 2 (Fin 2)} {Δ p t : ℝ} {x : Space G Δ}
    {n : ℕ → ℕ} {Z : Gap.Local c n} {y : Config 2 m}


private theorem permuted (hν : IsFreeBoundaryState betaChi ν)
    (hX : Admissible c X) (z : Spacing → Spacing) (a : Spacing)
    (l : Fin m → Fin 2) (e : Equiv.Perm (Fin 2)) (w : Fin m → Site) :
    Gap.pairing ν X (spinWord z a l w) = Gap.pairing ν X (spinWord z a (e ∘ l) w) := by
  let O : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2 := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e.symm
  have hg := (Threshold.reflected hν).2.1 O
  have hf := (show IsBoundedObservable X from .of_admissible hX).mul (spinWord_bounded z a l w)
  have hi := integral_map hg.aemeasurable hf.1.aestronglyMeasurable
  rw [hg.map_eq] at hi
  refine hi.trans (integral_congr_ae (.of_forall fun σ => ?_))
  have hu : X (Critical.rotate O σ) = X σ := hX.2.2.2.1 O σ _ (fun _ => rfl)
  dsimp only
  rw [hu]
  rfl

theorem local_permute (hv : Visible G F Δ p c x) (hc : G.IsConformal (fun _ => Δ))
    (hν : IsFreeBoundaryState betaChi ν) (hn : Tendsto n atTop atTop)
    (hz : Z.Presents ν z F 1) (l : Fin m → Fin 2) (e : Equiv.Perm (Fin 2))
    (hy : Function.Injective (Gap.withCenter y)) :
    Gap.target F c l y = Gap.target F c (e ∘ l) y := by
  let w (j : ℕ) := Stencil.site (mesh (n j)) ∘ y
  have hw : Tendsto (fun j => position (mesh (n j)) ∘ w j) atTop (𝓝 y) :=
    Stencil.tendsto_config (mesh_vanishing.comp hn) tendsto_const_nhds
  refine tendsto_nhds_unique (local_limit hv hc hz l w hy hw)
    ((local_limit hv hc hz (e ∘ l) w hy hw).congr fun j => ?_)
  exact (permuted hν (Z.admissible j) _ _ _ _ _).symm

theorem neutral_of_local (hv : Visible G F Δ p c x) (hc : G.IsConformal (fun _ => Δ))
    (hν : IsFreeBoundaryState betaChi ν) (hn : Tendsto n atTop atTop)
    (hz : Z.Presents ν z F 1) : Neutral x := by
  intro d l
  refine ⟨?_,?_,?_⟩
  · intro h z hz' _
    rw [zero_mul]
    exact (internal_of_local hv hc hν hn hz).state h hz'
  · intro e a ha _
    rw [one_smul,one_mul]
    let u := ha.word l
    let v := ha.word (e ∘ l)
    have hu := (represents_iff one_pos x).mp hv.unit u
    have ht := (represents_iff one_pos x).mp hv.unit v
    have hi : Function.Injective (Gap.withCenter u.outer) :=
      Fin.cons_injective_iff.mpr ⟨fun ⟨i,h⟩ => exterior_ne u.outside i h,u.outer_distinct⟩
    have he := local_permute hv hc hν hn hz l e hi
    rw [vector_eq_state,reading,one_smul] at hu ht
    exact hu.trans ((congrArg (· / ((1:ℝ)^(-(d:ℝ)*Δ) * u.scale Δ)) he).trans ht.symm)
  · intro a ha _
    rw [neg_one_smul,one_mul,(even_of_local hv hc hν hn hz).state l ha]

end Insertion.Radial.Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
