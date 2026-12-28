module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Fixed.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Fixed.Replacement
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Reading the constant and linear terms only needs stationary
contacts of length two. They exist in every real direction because
the formal force and its linear part vanish. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Fixed

open Filter Module PowerSeries Restriction Selection.Path
open scoped Topology

variable {ι : Type} [Fintype ι] {σ X V : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {l : Filter σ} {b : Basis ι ℝ X} {F : ι → MvPowerSeries ι ℂ}
  {Z : X → V} {raw : σ → FormalMultilinearSeries ℝ X V}

def Stationary (l : Filter σ) (b : Basis ι ℝ X) (F : ι → MvPowerSeries ι ℂ)
    (Z : X → V) (raw : σ → FormalMultilinearSeries ℝ X V) : Prop :=
  ∀ c : ℝ → X, ∀ v, HasFPowerSeriesAt c v 0 → c 0 = 0 →
    ∀ a : Terminal.Arc ι, IsLocalHom a → Represents a (chart b v) →
    ∀ m, (∀ i, ∀ k < m, coeff k (a (F i)) = 0) →
    ∃ t, Expands (Z ∘ c) t ∧
      ∀ k < m, Tendsto (fun s => pull raw (fun _ => v) s k) l (𝓝 (t k))

theorem straight (x : X) :
    ∃ v : FormalMultilinearSeries ℝ ℝ X,
      HasFPowerSeriesAt (fun t : ℝ => t • x) v 0 ∧ v.coeff 1 = x := by
  obtain ⟨v, hv⟩ := (analyticAt_id.smul analyticAt_const :
    AnalyticAt ℝ (fun t : ℝ => t • x) 0)
  have h : HasDerivAt (fun t : ℝ => t • x) x 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const x
  exact ⟨v, hv, hv.hasDerivAt.unique h⟩

theorem two {a : Terminal.Arc ι} (ha : IsLocalHom a)
    (hz : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (hd : ∀ i j, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (F i)) = 0) :
    ∀ i, ∀ k < 2, coeff k (a (F i)) = 0 := by
  intro i k hk
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · rw [coeff_zero_eq_constantCoeff_apply, constant ha, hz]
  have he := congrArg (coeff 0) (Terminal.derivative_arc a ha (F i))
  simpa only [coeff_derivative, zero_add, Nat.cast_zero, mul_one, map_sum,
    coeff_zero_eq_constantCoeff_apply, map_mul, constant ha, hd, zero_mul, Finset.sum_const_zero]
    using he

theorem Stationary.first (h : Stationary l b F Z raw)
    (hz : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (hd : ∀ i j, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (F i)) = 0)
    (hZ : AnalyticAt ℝ Z 0) (x : X) :
    Tendsto (fun s => origin (raw s)) l (𝓝 (Z 0)) ∧
    ∃ t, Expands (fun r => Z (r • x)) t ∧
      Tendsto (fun s => raw s 1 (fun _ => x)) l (𝓝 (t 1)) := by
  obtain ⟨v, hv, hv'⟩ := straight x
  obtain ⟨a, ha, hr⟩ := exists_arc (chart_zero b hv (zero_smul _ _))
  obtain ⟨t, ht, hp⟩ := h _ v hv (zero_smul _ _) a ha hr 2 (two ha hz hd)
  have h₀ := Restriction.constant (hZ.comp_of_eq hv.analyticAt (zero_smul _ _)) ht
  refine ⟨?_, t, ht, ?_⟩
  · have he := hp 0 (by decide)
    rw [h₀, Function.comp_apply, zero_smul] at he
    simpa only [pull, FormalMultilinearSeries.coeff, FormalMultilinearSeries.comp_coeff_zero',
      origin] using he
  have he := hp 1 (by decide)
  simp only [pull, FormalMultilinearSeries.coeff, FormalMultilinearSeries.comp_coeff_one] at he
  change Tendsto (fun s => raw s 1 (fun _ => v.coeff 1)) l (𝓝 (t 1)) at he
  rwa [hv'] at he

theorem Encodes.flat [FiniteDimensional ℝ X] [DecidableEq ι]
    {p : FormalMultilinearSeries ℝ X X} {u : σ → FormalMultilinearSeries ℝ X X}
    (h : Encodes b F p) (hu : ∀ k, Tendsto (fun s => u s k) l (𝓝 (p k)))
    (hz : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (hd : ∀ i j, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (F i)) = 0)
    (x : X) (k : ℕ) (hk : k ≤ 1) :
    Tendsto (fun s => u s k (fun _ => x)) l (𝓝 0) := by
  obtain ⟨v, hv, hv'⟩ := straight x
  obtain ⟨a, ha, hr⟩ := exists_arc (chart_zero b hv (zero_smul _ _))
  have he : (p.comp v).coeff k = 0 := by
    apply b.repr.injective
    ext i
    have h₁ := two ha hz hd i k (Nat.lt_succ_of_le hk)
    rw [h.along b ha hr hv (zero_smul _ _), Complex.ofReal_eq_zero] at h₁
    simpa only [map_zero, Finsupp.zero_apply] using h₁
  have hs : (p.comp v).coeff k = p k (fun _ => x) := by
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact p.comp_coeff_zero v _ _
    rw [FormalMultilinearSeries.coeff, FormalMultilinearSeries.comp_coeff_one]
    exact congrArg (p 1) (funext fun _ => hv')
  rw [hs] at he
  simpa only [he] using (hu k).eval (tendsto_const_nhds (x := fun _ => x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Fixed
end
