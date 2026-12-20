module

public import ONModel3D.StatisticalMechanics.Lateral.Product
public import ONModel3D.StatisticalMechanics.Lateral.Step

/-! Weighted transfer through a free column with a terminal buffer,
ising-ii/lateral.md, lines 16–28, and os/vector/surface.md, lines 78–88.
The first weighted bond separates two disjoint sets of rows, even when
the next bond is also weighted. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Lateral

open MeasureTheory Prism

variable {N : ℕ+} {ρ : ProbabilityMeasure (SpinConfiguration N)}
  {β : ℝ} {k : Fin 3} {B : Finset Site}

theorem terminal_step (hρ : IsGibbsState 0 ρ) (hβ : 0 ≤ β) (hB : ∀ x ∈ B, x k = 0)
    (U : ℤ → C(Pattern N B × Pattern N B,ℝ)) (s : ℤ) (i n j : ℕ)
    (F H : C(Pattern N B,ℝ))
    (hr : ∀ G : C(Pattern N B,ℝ),
      (∫ σ, G (rowAt k B (s+i+1) σ) * product k B U (s+i+1) n σ *
        freeWeight β (column k B (s+i+1) (n+j)) σ ∂ρ.toMeasure) =
        ∫ y, G y * (endWeight N B β y * H y) ∂reference N B) :
    (∫ σ, F (rowAt k B (s+i) σ) * product k B U (s+i) (n+1) σ *
      freeWeight β (column k B s (i+1+(n+j))) σ ∂ρ.toMeasure) =
      ∫ x, F x * ((spin N B hβ).state i x * push (spin N B hβ) (U (s+i)) H x)
        ∂reference N B := by
  let X := rowAt (N := N) k B (s+i)
  let Y := rowAt (N := N) k B (s+i+1)
  let D := column k B s i
  let E := column k B (s+i+1) (n+j)
  let P := product k B U (s+i+1) n
  let G : C(Pattern N B × Pattern N B,ℝ) :=
    ⟨fun p => F p.1 * U (s+i) p * kernel N B β p.1 p.2,
      ((F.continuous.comp continuous_fst).mul (U (s+i)).continuous).mul
        (((kernel N B β).continuous.comp continuous_fst).eval continuous_snd)⟩
  let J : C(SpinConfiguration N × SpinConfiguration N,ℝ) :=
    ⟨fun p => G (X p.1,Y p.2) * P p.2 * freeWeight β E p.2 * freeWeight β D p.1,
      (((G.continuous.comp (((continuous_rowAt _ _ _).comp continuous_fst).prodMk
        ((continuous_rowAt _ _ _).comp continuous_snd))).mul
          (P.continuous.comp continuous_snd)).mul
            ((continuous_freeWeight _ _).comp continuous_snd)).mul
              ((continuous_freeWeight _ _).comp continuous_fst)⟩
  have hD (τ : SpinConfiguration N) : DependsOn (fun σ => J (σ,τ)) (D : Set Site) := by
    intro σ ξ he
    have hx := (depends_rowAt k B (s+i)) fun y hy =>
      he y (level_subset_column k B s (le_refl i) hy)
    simp only [J, ContinuousMap.coe_mk, X, hx, depends_freeWeight β D he]
  have hE (σ : SpinConfiguration N) : DependsOn (fun τ => J (σ,τ)) (E : Set Site) := by
    intro τ ξ he
    have hsub : level k B (s+i+1) ⊆ E := by
      simpa only [Nat.cast_zero, add_zero] using
        level_subset_column k B (s+i+1) (Nat.zero_le (n+j))
    have hy := (depends_rowAt k B (s+i+1)) fun y h => he y (hsub h)
    have hp : P τ = P ξ := by
      apply depends_product
      intro y h
      obtain ⟨a, ha, hy⟩ := mem_column.mp h
      exact he y (level_subset_column k B (s+i+1) (ha.trans (Nat.le_add_right n j)) hy)
    simp only [J, ContinuousMap.coe_mk, Y, hy, hp, depends_freeWeight β E he]
  let V (x y : Pattern N B) := G (x,y) * (endWeight N B β y * H y)
  have hc : Continuous (Function.uncurry V) :=
    G.continuous.mul (((endWeight N B β).continuous.mul H.continuous).comp continuous_snd)
  let L : C(Pattern N B,ℝ) :=
    ⟨fun x => ∫ y, V x y ∂reference N B, by
      simpa only [Measure.restrict_univ] using
        continuous_parametric_integral_of_continuous (μ := reference N B) hc isCompact_univ⟩
  have hj (σ : SpinConfiguration N) :
      (∫ τ, J (σ,τ) ∂ρ.toMeasure) = L (X σ) * freeWeight β D σ := by
    let W : C(Pattern N B,ℝ) := ⟨fun y => G (X σ,y),
      G.continuous.comp (continuous_const.prodMk continuous_id)⟩
    simp only [J, ContinuousMap.coe_mk, integral_mul_const]
    exact congrArg (· * freeWeight β D σ) (hr W)
  refine Eq.trans ?_ ((integral_split hρ (disjoint_split hB s i (n+j)) J hD hE).trans ?_)
  · apply integral_congr_ae
    filter_upwards with σ
    simp only [J, G, P, X, Y, D, E, ContinuousMap.coe_mk, product_succ, freeWeight_split β hB]
    ac_rfl
  simp only [hj]
  refine (hasEnd_last hρ hβ hB s i L).trans ?_
  apply integral_congr_ae
  filter_upwards with x
  simp only [L, ContinuousMap.coe_mk, push_apply, spin_ρ, ← integral_mul_const,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [V, G, ContinuousMap.coe_mk, spin_T]
  ac_rfl

theorem terminal (hρ : IsGibbsState 0 ρ) (hβ : 0 ≤ β) (hB : ∀ x ∈ B, x k = 0)
    (U : ℤ → C(Pattern N B × Pattern N B,ℝ)) (s : ℤ) (n j : ℕ) (F : C(Pattern N B,ℝ)) :
    (∫ σ, F (rowAt k B s σ) * product k B U s n σ *
      freeWeight β (column k B s (n+j)) σ ∂ρ.toMeasure) =
      ∫ x, F x * (endWeight N B β x * run (spin N B hβ) U s n ((spin N B hβ).state j) x)
        ∂reference N B := by
  induction n generalizing s F with
  | zero =>
    rw [product_zero, Nat.zero_add, run_zero]
    simpa only [ContinuousMap.one_apply, mul_one] using hasEnd_first hρ hβ hB s j F
  | succ n ih =>
    have he := terminal_step hρ hβ hB U s 0 n j F
      (run (spin N B hβ) U (s+1) n ((spin N B hβ).state j))
      (by simpa only [Nat.cast_zero, add_zero] using ih (s+1))
    simpa only [Nat.cast_zero, add_zero, Nat.zero_add, show 1+(n+j) = n+1+j by omega,
      Transfer.state_zero, spin_b, run_succ] using he

end QFTModel.ONModel3D.StatisticalMechanics.Lateral
end
