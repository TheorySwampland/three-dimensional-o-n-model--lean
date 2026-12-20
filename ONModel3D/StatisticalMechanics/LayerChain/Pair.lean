module

public import ONModel3D.StatisticalMechanics.Window
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Split

/-! The two-window density of center-plane/short.md, lines 7–14.
The second copy has the same indexing as the first, with its sites
translated by a fixed lattice vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerChain

open MeasureTheory PhaseDiagram

variable {N : ℕ+} {B : Finset Site} {a : Site} {β : ℝ}
  {μ : ProbabilityMeasure (SpinConfiguration N)}

def shiftRead (B : Finset Site) (a : Site) (σ : SpinConfiguration N) : Pattern N B :=
  fun x => σ (x.val + a)

theorem continuous_shiftRead (B : Finset Site) (a : Site) :
    Continuous (shiftRead (N := N) B a) :=
  continuous_pi fun x => continuous_apply (x.val + a)

theorem shiftRead_zero (B : Finset Site) (σ : SpinConfiguration N) :
    shiftRead B 0 σ = fun x => σ x.val := by
  funext x
  simp [shiftRead]

theorem shiftRead_shift (B : Finset Site) (a b : Site) (σ : SpinConfiguration N) :
    shiftRead B a (shift b σ) = shiftRead B (a + b) σ := by
  funext x
  simp only [shiftRead, shift, add_comm b, add_assoc]

def shiftEquiv (B : Finset Site) (a : Site) :
    ↥B ≃ ↥(B.image (fun x => x + a)) where
  toFun x := ⟨x.val + a, Finset.mem_image_of_mem _ x.property⟩
  invFun y := ⟨y.val - a, by
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp y.property
    rwa [← he, add_sub_cancel_right]⟩
  left_inv x := Subtype.ext (add_sub_cancel_right _ _)
  right_inv y := Subtype.ext (sub_add_cancel _ _)

def pairEquiv (h : Disjoint B (B.image (fun x => x + a))) :
    ↥B ⊕ ↥B ≃ ↥(B ∪ B.image (fun x => x + a)) :=
  ((Equiv.refl ↥B).sumCongr (shiftEquiv B a)).trans (Equiv.Finset.union _ _ h)

theorem continuous_joinSpins {I J T : Type} (e : I ⊕ J ≃ T) :
    Continuous (joinSpins N e) := by
  apply continuous_pi
  intro t
  obtain ⟨i | j, rfl⟩ := e.surjective t
  · exact ((continuous_apply i).comp continuous_fst).congr
      fun p => (joinSpins_left e p.1 p.2 i).symm
  · exact ((continuous_apply j).comp continuous_snd).congr
      fun p => (joinSpins_right e p.1 p.2 j).symm

def pairDensity (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration N))
    (B : Finset Site) (a : Site) (h : Disjoint B (B.image (fun x => x + a))) :
    C(Pattern N B × Pattern N B, ℝ) :=
  (windowDensity N (B ∪ B.image (fun x => x + a)) (β, μ)).comp
    ⟨joinSpins N (pairEquiv h), continuous_joinSpins _⟩

theorem pairDensity_pos (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration N))
    (B : Finset Site) (a : Site) (h : Disjoint B (B.image (fun x => x + a)))
    (p : Pattern N B × Pattern N B) : 0 < pairDensity β μ B a h p :=
  windowDensity_pos β μ (joinSpins N (pairEquiv h) p)

theorem integral_pairDensity_prod (hg : IsGibbsState β μ)
    (h : Disjoint B (B.image (fun x => x + a))) (F : C(Pattern N B × Pattern N B, ℝ)) :
    (∫ σ, F (shiftRead B 0 σ, shiftRead B a σ) ∂μ.toMeasure) =
    ∫ p, F p * pairDensity β μ B a h p ∂(reference N B).prod (reference N B) := by
  let S := B ∪ B.image (fun x => x + a)
  let e : ↥B ⊕ ↥B ≃ ↥S := pairEquiv h
  let G : C(Pattern N S, ℝ) :=
    ⟨fun η => F (fun x => η (e (.inl x)), fun x => η (e (.inr x))),
      F.continuous.comp ((continuous_pi fun x => continuous_apply (e (.inl x))).prodMk
        (continuous_pi fun x => continuous_apply (e (.inr x))))⟩
  have hobs (σ : SpinConfiguration N) : F (shiftRead B 0 σ, shiftRead B a σ) = observe G σ := by
    rw [shiftRead_zero]
    rfl
  have hG (p : Pattern N B × Pattern N B) : G (joinSpins N e p) = F p := by
    rcases p with ⟨x, y⟩
    exact congrArg F (Prod.ext (funext (joinSpins_left e x y)) (funext (joinSpins_right e x y)))
  simp_rw [hobs]
  rw [integral_windowDensity (resamplesWindow_of_gibbs hg S)]
  refine ((joinSpins_preserving N e).integral_comp'
    (fun η => G η * windowDensity N S (β, μ) η)).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with p
  rw [hG]
  rfl

theorem integral_pairDensity (hg : IsGibbsState β μ)
    (h : Disjoint B (B.image (fun x => x + a))) (F : C(Pattern N B × Pattern N B, ℝ)) :
    (∫ σ, F (shiftRead B 0 σ, shiftRead B a σ) ∂μ.toMeasure) =
    ∫ x, ∫ y, F (x, y) * pairDensity β μ B a h (x, y) ∂reference N B ∂reference N B := by
  rw [integral_pairDensity_prod hg h F]
  exact integral_prod _
    ((F.continuous.mul (pairDensity β μ B a h).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _))

end QFTModel.ONModel3D.StatisticalMechanics.LayerChain
end
end
