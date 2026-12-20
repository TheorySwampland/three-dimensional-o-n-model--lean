module

public import ONModel3D.StatisticalMechanics.LayerBridge.Interior
public import ONModel3D.StatisticalMechanics.LayerBridge.Ends
public import ONModel3D.StatisticalMechanics.LayerBridge.Gate
public import ONModel3D.StatisticalMechanics.LayerBridge.Padding

/-! The conditional transfer formula for two fixed faces after removal
of the lateral bonds, ising-ii/lateral.md, lines 57–66, and
os/vector/bridge.md, lines 97–105. Use the same two end factors in the
numerator and the unmodified partition function. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge

open MeasureTheory Prism Lateral

variable {N : ℕ+} {β : ℝ} {B : Finset Site} {k : Fin 3}

private theorem integral_filled_ends (hβ : 0 ≤ β) (hB : ∀ x ∈ B, x k = 0)
    (s : ℤ) (n : ℕ) (σ : SpinConfiguration N) (U : ℤ → C(Pattern N B × Pattern N B, ℝ))
    (F G : C(Pattern N B, ℝ)) :
    let D := column k B s n
    let A := spin N B hβ
    (∫ η, (let τ := fillRegion D σ η
           F (rowAt k B s τ) * G (rowAt k B (s+n) τ) * product k B U s n τ * freeWeight β D τ)
      ∂reference N D) = A.pairing (F * A.b) (run A U s n (G * A.b)) := by
  intro D A
  obtain ⟨ρ, hρ⟩ := exists_gibbs N 0
  let H : C(SpinConfiguration N, ℝ) :=
    ⟨fun τ => F (rowAt k B s τ) * G (rowAt k B (s+n) τ) * product k B U s n τ *
      freeWeight β D τ,
      (((F.continuous.comp (continuous_rowAt _ _ _)).mul
        (G.continuous.comp (continuous_rowAt _ _ _))).mul
        (product k B U s n).continuous).mul (continuous_freeWeight _ _)⟩
  have hd : DependsOn (⇑H) (D : Set Site) := by
    intro τ ξ he
    have hsub : level k B s ⊆ D := by
      simpa only [Nat.cast_zero, add_zero] using level_subset_column k B s (Nat.zero_le n)
    have hl := depends_rowAt k B s fun x hx => he x (hsub hx)
    have hr := depends_rowAt k B (s+n) fun x hx => he x (level_subset_column k B s le_rfl hx)
    simp only [H, ContinuousMap.coe_mk, hl, hr, depends_product k B U s n he, depends_freeWeight β D he]
  exact (integral_reference hρ D H hd σ).symm.trans (integral_ends hρ hβ hB U s n F G)

theorem integral_gate (hβ : 0 ≤ β) (hB : ∀ x ∈ B, x k = 0)
    (t : ℤ) (n : ℕ) (σ : SpinConfiguration N) (U : ℤ → C(Pattern N B × Pattern N B, ℝ)) :
    let D := column k B (t+1) n
    let Ω := column k B t (n+2)
    let A := spin N B hβ
    let x := rowAt k B t σ
    let y := rowAt k B (t+n+2) σ
    (∫ η, product k B U (t+1) n (fillRegion D σ η) * gateDensity β D Ω σ η
      ∂reference N D) = A.pairing (A.T x) (run A U (t+1) n (A.T y)) / power A (n+1) x y := by
  intro D Ω A x y
  obtain ⟨c, hc, he⟩ := gated_column β hB t n σ
  let F (z : Pattern N B) := A.b z • kernel N B β z
  have hf (z : Pattern N B) : F z * A.b = A.T z := by
    ext v
    rw [ContinuousMap.mul_apply]
    rfl
  let d := c / (A.b x * A.b y)
  have hp := mul_pos (A.b_pos x) (A.b_pos y)
  have hd : 0 < d := div_pos hc hp
  have hmul : d * (A.b x * A.b y) = c := div_mul_cancel₀ _ hp.ne'
  have htest (V : ℤ → C(Pattern N B × Pattern N B, ℝ)) :
      (∫ η, product k B V (t+1) n (fillRegion D σ η) * gated β D Ω σ η ∂reference N D) =
        d * A.pairing (A.T x) (run A V (t+1) n (A.T y)) := by
    rw [← hf x, ← hf y]
    refine Eq.trans ?_ (congrArg (d * ·) (integral_filled_ends hβ hB (t+1) n σ V (F x) (F y)))
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with η
    let τ := fillRegion D σ η
    have hh : gated β D Ω σ η = c * (kernel N B β x (rowAt k B (t+1) τ) *
        kernel N B β y (rowAt k B (t+1+n) τ) * freeWeight β D τ) := he η
    rw [hh, ← hmul]
    simp only [F, ContinuousMap.smul_apply, smul_eq_mul]
    unfold τ
    ac_rfl
  have hden : (∫ η, gated β D Ω σ η ∂reference N D) = d * power A (n+1) x y := by
    simpa only [product_apply, ContinuousMap.one_apply, Finset.prod_const_one, one_mul,
      pairing_one] using htest (fun _ => 1)
  simp only [gateDensity, ← mul_div_assoc, integral_div, htest, hden, mul_div_mul_left _ _ hd.ne']

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge
end
