module

public import ONModel3D.StatisticalMechanics.Prism.Reference
public import ONModel3D.StatisticalMechanics.Prism.Spin
public import ONModel3D.StatisticalMechanics.Prism.Edge

/-! Factorizing the free spin integral at a specified bond gives an edge of
the transfer operator. The two subcolumns may each consist of just one row.
See ising-ii/prism/bridge.md, lines 3–8 and 42–52. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ} {k : Fin 3} {B S : Finset Site}
  {ρ μ ν : ProbabilityMeasure (SpinConfiguration N)}

def HasEnd (ρ : ProbabilityMeasure (SpinConfiguration N)) (hβ : 0 ≤ β) (k : Fin 3)
    (B : Finset Site) (t : ℤ) (n : ℕ) (s : ℤ) : Prop :=
  ∀ F : C(Pattern N B,ℝ),
    (∫ σ, F (rowAt k B s σ) * freeWeight β (column k B t n) σ ∂ρ.toMeasure) =
      ∫ x, F x * (endWeight N B β x * (spin N B hβ).state n x) ∂reference N B

theorem hasEnd_zero (hρ : IsGibbsState 0 ρ) (hβ : 0 ≤ β) (k : Fin 3)
    (B : Finset Site) (t : ℤ) : HasEnd ρ hβ k B t 0 t := by
  intro F
  simp only [column_zero,freeWeight_level,Transfer.state_zero,spin_b,← sq,endWeight_sq]
  exact integral_rowAt hρ k B t ⟨fun x => F x * weight β B 0 x,
    F.continuous.mul (continuous_weight _ _ _)⟩

theorem integral_cut (hρ : IsGibbsState 0 ρ) (hβ : 0 ≤ β) (hB : ∀ x ∈ B, x k = 0)
    (t : ℤ) (m n : ℕ) (hl : HasEnd ρ hβ k B t m (t+m))
    (hr : HasEnd ρ hβ k B (t+m+1) n (t+m+1)) (F : C(Pattern N B × Pattern N B,ℝ)) :
    (∫ σ, F (rowAt k B (t+m) σ,rowAt k B (t+m+1) σ) *
      freeWeight β (column k B t (m+1+n)) σ ∂ρ.toMeasure) =
      ∫ x, ∫ y, F (x,y) * (spin N B hβ).density m n (x,y)
        ∂reference N B ∂reference N B := by
  let A := spin N B hβ
  let b := endWeight N B β
  let X := rowAt (N := N) k B (t+m)
  let Y := rowAt (N := N) k B (t+m+1)
  let D := column k B t m
  let E := column k B (t+m+1) n
  let G : C(Pattern N B × Pattern N B,ℝ) :=
    ⟨fun p => F p * kernel N B β p.1 p.2,
      F.continuous.mul (((kernel N B β).continuous.comp continuous_fst).eval continuous_snd)⟩
  let J : C(SpinConfiguration N × SpinConfiguration N,ℝ) :=
    ⟨fun p => G (X p.1,Y p.2) * freeWeight β E p.2 * freeWeight β D p.1,
      ((G.continuous.comp (((continuous_rowAt _ _ _).comp continuous_fst).prodMk
        ((continuous_rowAt _ _ _).comp continuous_snd))).mul
        ((continuous_freeWeight _ _).comp continuous_snd)).mul
          ((continuous_freeWeight _ _).comp continuous_fst)⟩
  have hD (τ : SpinConfiguration N) : DependsOn (fun σ => J (σ,τ)) (D:Set Site) := by
    intro σ ξ he
    have hx := (depends_rowAt k B (t+m)) fun y hy =>
      he y (level_subset_column k B t (le_refl m) hy)
    simp only [J,ContinuousMap.coe_mk,X,hx,depends_freeWeight β D he]
  have hE (σ : SpinConfiguration N) : DependsOn (fun τ => J (σ,τ)) (E:Set Site) := by
    intro τ ξ he
    have hsub : level k B (t+m+1) ⊆ E := by
      simpa only [Nat.cast_zero,add_zero] using
        level_subset_column k B (t+m+1) (Nat.zero_le n)
    have hy := (depends_rowAt k B (t+m+1)) fun y h => he y (hsub h)
    simp only [J,ContinuousMap.coe_mk,Y,hy,depends_freeWeight β E he]
  let P (x y : Pattern N B) := G (x,y) * (b y * A.state n y)
  have hc : Continuous (Function.uncurry P) :=
    G.continuous.mul ((b.continuous.mul (A.state n).continuous).comp continuous_snd)
  let L : C(Pattern N B,ℝ) :=
    ⟨fun x => ∫ y, P x y ∂reference N B,by
      simpa only [Measure.restrict_univ] using
        continuous_parametric_integral_of_continuous (μ := reference N B) hc isCompact_univ⟩
  have hj (σ : SpinConfiguration N) :
      (∫ τ, J (σ,τ) ∂ρ.toMeasure) = L (X σ) * freeWeight β D σ := by
    let W : C(Pattern N B,ℝ) := ⟨fun y => G (X σ,y),
      G.continuous.comp (continuous_const.prodMk continuous_id)⟩
    simp only [J,ContinuousMap.coe_mk,integral_mul_const]
    exact congrArg (· * freeWeight β D σ) (hr W)
  refine Eq.trans ?_ ((integral_split hρ (disjoint_split hB t m n) J hD hE).trans ?_)
  · apply integral_congr_ae
    filter_upwards with σ
    simp only [J,G,X,Y,D,E,ContinuousMap.coe_mk,freeWeight_split β hB]
    ac_rfl
  simp only [hj]
  refine (hl L).trans ?_
  apply integral_congr_ae
  filter_upwards with x
  simp only [L,ContinuousMap.coe_mk,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with y
  simp only [P,G,b,A,ContinuousMap.coe_mk,Transfer.density_apply,spin_T]
  ac_rfl

end QFTModel.ONModel3D.StatisticalMechanics.Prism
end
