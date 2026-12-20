module

public import ONModel3D.StatisticalMechanics.LayerChain.Cube
public import ONModel3D.StatisticalMechanics.LayerChain.Interior

/-! A translated slice of a cube is one row of the finite chain.
These changes of coordinates are used in center-plane/short.md, lines 26–30. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerChain

open MeasureTheory

variable {N : ℕ+} {β : ℝ} {μ ρ : ProbabilityMeasure (SpinConfiguration N)}
  {x : Site} {h : ℤ} {i n : ℕ}

def strip (k : Fin 3) (R : ℕ) (x : Site) (h : ℤ) : Set Site :=
  {z | z k = h ∧ x + z ∈ box R}

theorem factor_strip (k : Fin 3) (R : ℕ) (ht : IsTranslationInvariant μ)
    (hg : IsGibbsState β μ) (hz : IsGibbsState 0 ρ) (hi : x k + h = -(R : ℤ) + i)
    (F : C(SpinConfiguration N, ℝ)) (hF : DependsOn F (strip k R x h)) :
    let D := cubeStack k R ht hg hz
    ∃ T : C(D.Row, ℝ), ∀ σ, F (shift x σ) = T (D.row i σ) := by
  let D := cubeStack k R ht hg hz
  obtain ⟨τ⟩ := nonempty_of_isProbabilityMeasure μ.toMeasure
  let T : C(D.Row, ℝ) := ⟨fun η => F (shift (x - D.offset i) (fillRegion D.B τ η)),
    F.continuous.comp ((continuous_shift _).comp (continuous_fill _ _))⟩
  refine ⟨T, fun σ => ?_⟩
  change F (shift x σ) = F (shift (x - D.offset i) (fillRegion D.B τ (D.row i σ)))
  apply hF
  rintro z ⟨hk, hb⟩
  have hzi : (x + z) k = -(R : ℤ) + i := by rw [Pi.add_apply, hk, hi]
  obtain ⟨u, hu⟩ := exists_row_site k R ht hg hz hb hzi
  have he : x - D.offset i + z = u.val := by
    rw [sub_add_eq_add_sub, ← hu, add_sub_cancel_right]
  change σ (x + z) = fillRegion D.B τ (D.row i σ) (x - D.offset i + z)
  rw [he, fillRegion, dite_eq_left u.property, ← hu]
  rfl

theorem depends_strip (k : Fin 3) (R : ℕ) (ht : IsTranslationInvariant μ)
    (hg : IsGibbsState β μ) (hz : IsGibbsState 0 ρ) (hi : x k + h = -(R : ℤ) + i)
    (hle : i ≤ 2 * R) (T : C((cubeStack k R ht hg hz).Row, ℝ)) :
    DependsOn (fun σ => T ((cubeStack k R ht hg hz).row i (shift (-x) σ)))
      (strip k R x h) := by
  let D := cubeStack k R ht hg hz
  intro σ τ he
  apply congrArg T
  funext u
  apply he (-x + (u.val + D.offset i))
  constructor
  · have hu : (u.val + D.offset i) k = -(R : ℤ) + i := D.height i u
    rw [Pi.add_apply, Pi.neg_apply, hu]
    omega
  · rw [add_neg_cancel_left]
    exact row_site_mem k R ht hg hz hle u

theorem interior_index (k : Fin 3) (hx : x ∈ box n) :
    ∃ i : ℕ, i + 2 ≤ 2 * (2 * n + 1) ∧
      x k + (-1) = -((2 * n + 1 : ℕ) : ℤ) + i := by
  have hk := (PhaseDiagram.Pressure.box_mem_iff _ _).mp hx k
  exact ⟨(x k + 2 * (n : ℤ)).toNat, by omega, by omega⟩

end QFTModel.ONModel3D.StatisticalMechanics.LayerChain
end
