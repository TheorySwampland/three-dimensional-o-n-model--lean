module

public import ONModel3D.StatisticalMechanics.LayerBridge.Conditional
public import ONModel3D.StatisticalMechanics.LayerBridge.Interval

/-! The middle row between two fixed ends, os/vector/bridge.md,
lines 97–105. For a positive number of internal steps put the test
between the two central transfers. For one internal row evaluate the
normalized density directly. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation

open MeasureTheory Prism Lateral

variable {N : ℕ+} {β : ℝ} {k : Fin 3} {B : Finset Site}

private theorem single_row (hβ : 0 ≤ β) (hB : ∀ x ∈ B, x k = 0) (t : ℤ)
    (σ : SpinConfiguration N) (F : C(Pattern N B, ℝ)) :
    let D := column k B (t+1) 0
    let Ω := column k B t 2
    let A := spin N B hβ
    let x := rowAt k B t σ
    let y := rowAt k B (t+2) σ
    (∫ η, F (rowAt k B (t+1) (fillRegion D σ η)) * gateDensity β D Ω σ η
      ∂reference N D) =
      (∫ z, F z * (A.T x z * A.T y z) ∂reference N B) / power A 1 x y := by
  intro D Ω A x y
  obtain ⟨ρ, hρ⟩ := exists_gibbs N 0
  obtain ⟨c, hc, he⟩ := gated_column β hB t 0 σ
  simp only [Nat.cast_zero, add_zero, Nat.zero_add] at he
  let Z := rowAt (N := N) k B (t+1)
  have hrow (H : C(Pattern N B, ℝ)) :
      (∫ η, H (Z (fillRegion D σ η)) ∂reference N D) = ∫ z, H z ∂reference N B := by
    let T : C(SpinConfiguration N, ℝ) := H.comp ⟨Z, continuous_rowAt _ _ _⟩
    have hd : DependsOn (⇑T) (D : Set Site) := by
      unfold D
      rw [column_zero]
      exact fun _ _ h => congrArg H (depends_rowAt k B (t+1) h)
    exact (integral_reference hρ D T hd σ).symm.trans (integral_rowAt hρ k B (t+1) H)
  let d := c / (A.b x * A.b y)
  have hp := mul_pos (A.b_pos x) (A.b_pos y)
  have hd : 0 < d := div_pos hc hp
  have hmul : d * (A.b x * A.b y) = c := div_mul_cancel₀ _ hp.ne'
  have hf (τ : SpinConfiguration N) : freeWeight β D τ = A.b (Z τ) * A.b (Z τ) := by
    unfold D A
    rw [column_zero, freeWeight_level, spin_b, ← sq, endWeight_sq]
  have hg (η : Pattern N D) :
      gated β D Ω σ η = d * (A.T x (Z (fillRegion D σ η)) * A.T y (Z (fillRegion D σ η))) := by
    change gated β (column k B (t+1) 0) (column k B t 2) σ η = _
    rw [he η, ← hmul]
    have hw := hf (fillRegion D σ η)
    change _ * (_ * _ * freeWeight β D (fillRegion D σ η)) = _
    rw [hw]
    simp only [A, x, y, Z, spin_T, spin_b]
    ac_rfl
  have hn (H : C(Pattern N B, ℝ)) :
      (∫ η, H (Z (fillRegion D σ η)) * gated β D Ω σ η ∂reference N D) =
        d * ∫ z, H z * (A.T x z * A.T y z) ∂reference N B := by
    have hh := hrow (H * (A.T x * A.T y))
    simp only [ContinuousMap.mul_apply] at hh
    rw [← hh, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with η
    rw [hg]
    ac_rfl
  have hz : (∫ η, gated β D Ω σ η ∂reference N D) = d * power A 1 x y := by
    have hi : power A 1 x y = A.pairing (A.T x) (A.T y) := by
      simpa only [power_zero] using power_add A 0 0 x y
    rw [hi, Transfer.pairing, show A.ρ = reference N B from spin_ρ N B hβ]
    simpa only [ContinuousMap.one_apply, one_mul] using hn 1
  change (∫ η, F (Z (fillRegion D σ η)) * gateDensity β D Ω σ η ∂reference N D) = _
  simp only [gateDensity, ← mul_div_assoc, integral_div, hn, hz, mul_div_mul_left _ _ hd.ne']

private def middleTest {X : Type} [TopologicalSpace X] (s : ℤ) (F : C(X, ℝ)) (u : ℤ) :
    C(X × X, ℝ) := if u = s then F.comp ⟨Prod.snd, continuous_snd⟩ else 1

private theorem product_middle (s : ℤ) (F : C(Pattern N B, ℝ)) (σ : SpinConfiguration N) :
    product k B (middleTest s F) s 2 σ = F (rowAt k B (s+1) σ) := by
  rw [product_succ, product_succ, product_zero]
  simp [middleTest]

private theorem run_middle {X : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] [T2Space X]
    (A : Transfer X) (s : ℤ) (F G : C(X, ℝ)) :
    run A (middleTest s F) s 2 G = A.evolve (F * A.evolve G) := by
  rw [run_succ, run_succ, run_zero, show middleTest s F (s+1) = 1 from ite_eq_right (by omega),
    push_one]
  ext x
  simp [push_apply, middleTest, Transfer.evolve_apply]

theorem gate_middle (hβ : 0 ≤ β) (hB : ∀ x ∈ B, x k = 0) (t : ℤ) (r : ℕ)
    (σ : SpinConfiguration N) (F : C(Pattern N B, ℝ)) :
    let D := column k B (t+1) (2*r)
    let Ω := column k B t (2*r+2)
    let A := spin N B hβ
    let x := rowAt k B t σ
    let y := rowAt k B (t+(2*r : ℕ)+2) σ
    (∫ η, F (rowAt k B (t+1+r) (fillRegion D σ η)) * gateDensity β D Ω σ η
      ∂reference N D) =
      (∫ z, F z * (power A r x z * power A r y z) ∂reference N B) / power A (2*r+1) x y := by
  cases r with
  | zero =>
    simpa only [Nat.mul_zero, Nat.cast_zero, add_zero, Nat.zero_add, power_zero]
      using single_row hβ hB t σ F
  | succ r =>
    let s := t + 1 + (r : ℤ)
    let U := middleTest s F
    have he := integral_gate hβ hB t (r+2+r) σ (pad U s 2)
    have hp := product_pad k B U s 2 r
    have ha := pairing_pad (spin N B hβ) U s 2 r
    rw [show s - (r : ℤ) = t+1 by unfold s; omega] at hp ha
    dsimp only at he ⊢
    rw [hp, ha, show r+2+r = 2*(r+1) by omega] at he
    simp only [U, product_middle, run_middle, Transfer.evolve_symm, ← power_succ,
      show s+1 = t+1+↑(r+1 : ℕ) by unfold s; omega] at he
    rw [he, Transfer.pairing, spin_ρ]
    congr 1
    apply integral_congr_ae
    filter_upwards with z
    rw [ContinuousMap.mul_apply]
    ac_rfl

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation
end
end
