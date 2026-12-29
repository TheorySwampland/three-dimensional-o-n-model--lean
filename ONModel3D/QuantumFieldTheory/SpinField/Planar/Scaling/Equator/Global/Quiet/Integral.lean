module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Symmetric

/-! One common average is applied to the pole and every pair of
symmetric additions. The number of terms is fixed before a limit. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet

open Filter Set MeasureTheory
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {J : Ω → ℝ} {K : ℕ → Ω → ℝ} {n : ℕ}

theorem reading_mul (a J : ℝ) (K : ℕ → ℝ) (n : ℕ) :
    a * reading J K n = reading (a * J) (fun k => a * K k) n := by
  simp only [reading, prefixCost, mul_sub, ← Finset.mul_sum]
  ring

theorem integrable_reading (hJ : Integrable J μ)
    (hK : ∀ k : ℕ, 0 < k → k + 2 ≤ 12*n → Integrable (K k) μ) :
    Integrable (fun x => reading (J x) (fun k => K k x) n) μ := by
  refine hJ.sub (Integrable.const_mul ?_ (2 : ℝ))
  refine integrable_finsetSum _ fun l hl => integrable_finsetSum _ fun k hk => ?_
  obtain ⟨_, hl⟩ := Finset.mem_Ioc.mp hl
  obtain ⟨hk, hk'⟩ := Finset.mem_Ioc.mp hk
  exact hK k hk (by omega)

theorem integral_reading (hJ : Integrable J μ)
    (hK : ∀ k : ℕ, 0 < k → k + 2 ≤ 12*n → Integrable (K k) μ) :
    (∫ x, reading (J x) (fun k => K k x) n ∂μ) =
      reading (∫ x, J x ∂μ) (fun k => ∫ x, K k x ∂μ) n := by
  have hh : ∀ l ∈ Finset.Ioc (4*n) (12*n), ∀ k ∈ Finset.Ioc 0 (l-2),
      Integrable (K k) μ := by
    intro l hl k hk
    obtain ⟨_, hl⟩ := Finset.mem_Ioc.mp hl
    obtain ⟨hk, hk'⟩ := Finset.mem_Ioc.mp hk
    exact hK k hk (by omega)
  have hl : ∀ l ∈ Finset.Ioc (4*n) (12*n),
      Integrable (fun x => prefixCost (fun k => K k x) (l-2)) μ :=
    fun l h => integrable_finsetSum _ (hh l h)
  simp only [reading]
  rw [integral_sub hJ ((integrable_finsetSum _ hl).const_mul 2),
    integral_const_mul, integral_finsetSum _ hl]
  exact congrArg (fun b => (∫ x, J x ∂μ) - 2 * b)
    (Finset.sum_congr rfl fun l h => integral_finsetSum _ (hh l h))

/-- Each selected charge needs a limit only for the range on which
its two added pieces are separated. -/
theorem tendsto_reading {α : Type*} {l : Filter α} {s : α → ℝ} {f : ℕ → α → ℝ}
    {j : ℝ} {g : ℕ → ℝ} (hj : Tendsto s l (𝓝 j))
    (hg : ∀ k : ℕ, 0 < k → k+2 ≤ 12*n → Tendsto (f k) l (𝓝 (g k))) :
    Tendsto (fun i => reading (s i) (fun k => f k i) n) l (𝓝 (reading j g n)) := by
  unfold reading prefixCost
  refine hj.sub (Tendsto.const_mul _ (tendsto_finsetSum _ fun m hm =>
    tendsto_finsetSum _ fun k hk => ?_))
  obtain ⟨_, hm⟩ := Finset.mem_Ioc.mp hm
  obtain ⟨hk, hk'⟩ := Finset.mem_Ioc.mp hk
  exact hg k hk (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet
