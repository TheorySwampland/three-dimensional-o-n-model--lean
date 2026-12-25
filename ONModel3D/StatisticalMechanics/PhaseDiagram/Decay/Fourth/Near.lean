module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Distant
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Contract
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Lone

/-! The averages near two separated pairs, summable/double.md (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth

open MeasureTheory Filter InnerProductSpace
open Infrared (scalarLaplace)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Laplacian

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {Λ : (ℕ → ℝ) →ₗ[ℝ] ℝ}

/-- The cost at the scale `k - M` averages to one. -/
theorem cost_average (I : Input β i j ν) (hd : Divergent (deficit i j ν))
    (hΛ : IsAverage (deficit i j ν) Λ) (M r : ℕ) :
    Mild (deficit i j ν) (fun k => |shell i j ν (k-M)| + deficit i j ν (k-M+r)) ∧
      Λ (fun k => |shell i j ν (k-M)| + deficit i j ν (k-M+r)) = 1 := by
  have h1 : Mild (deficit i j ν) fun k => |shell i j ν k| :=
    (shell_mild I hd).mono fun k => (abs_abs _).le
  have h2 : Mild (deficit i j ν) fun k => deficit i j ν (k+r) := (Mild.self hd).laterN hd r
  refine ⟨(h1.earlier hd M).add (h2.earlier hd M),?_⟩
  have e1 := (hΛ.back hd h1 M).trans
    (hΛ.summable _ (by simpa only [abs_abs] using I.energy.abs))
  have e2 := hΛ.back hd h2 M
  rw [hΛ.shiftN hd (.self hd),hΛ.norm] at e2
  refine (map_add Λ (fun k => |shell i j ν (k-M)|) fun k => deficit i j ν (k-M+r)).trans ?_
  rw [e1,e2,zero_add]

/-- The raw cost in infrared units. -/
theorem rawCost_le (I : Input β i j ν) {C : ℝ} (hC : 0 ≤ C) {s : Shape} {q m : ℕ} (hq : 1 ≤ q)
    {S : ℝ} (ha : s.amplitude^2 = 16^(q+m)) (hs : s.star^2 ≤ 16^m * S) (hS : 0 ≤ S) :
    rawCost i j ν C s q ≤ 16^m * 1024^q * ((s.potential^2 * s.plain^2 * (729 * 64^3 * C * 32^3) +
      3 * S * s.plain^2 * 1024^3) * (|shell i j ν q| + deficit i j ν (q+3))) := by
  have hd := deficit_nonneg I.positive (q+3)
  have h1 := I.shell_nonneg hq
  have e1 : (16:ℝ)^(q+m) * (64^(q+3) * inserted i j ν (axis (2^q)) * 32^(q+3)) =
      16^m * 1024^q * (64^3 * 32^3 * shell i j ν q) := by
    rw [shell,pow_add,pow_add,pow_add,show (1024:ℝ)^q = 16^q * 64^q by rw [← mul_pow]; norm_num]
    ring
  have h2 : 3 * (s.star^2 * s.plain^2 * (1024^(q+3) * deficit i j ν (q+3))) ≤
      16^m * 1024^q * (3 * S * s.plain^2 * 1024^3 * deficit i j ν (q+3)) := by
    have := mul_le_mul_of_nonneg_right hs
      (by positivity : 0 ≤ 3 * (s.plain^2 * (1024^(q+3) * deficit i j ν (q+3))))
    rw [pow_add] at this ⊢
    linarith
  rw [abs_of_nonneg h1]
  have h3 : rawCost i j ν C s q = (16:ℝ)^(q+m) * (64^(q+3) * inserted i j ν (axis (2^q)) *
      32^(q+3)) * (s.potential^2 * s.plain^2 * 729 * C) +
        3 * (s.star^2 * s.plain^2 * (1024^(q+3) * deficit i j ν (q+3))) := by
    rw [rawCost,ha]
    ring
  rw [h3,e1]
  have h4 : 0 ≤ 16^m * 1024^q * (s.potential^2 * s.plain^2 * (729 * 64^3 * C * 32^3) *
      deficit i j ν (q+3)) := by positivity
  have h5 : 0 ≤ 16^m * 1024^q * (3 * S * s.plain^2 * 1024^3 * shell i j ν q) := by positivity
  linarith

/-- The product of the two costs with the gain of the prediction. -/
theorem gain_eq {k m : ℕ} (h3 : 3 ≤ k) (hm : m ≤ k) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt ((16^3 * 1024^(k-3) * x) * ((16^m * 1024^(k-m) * y) * (2^(k-m) / 2^(k-3)))) ≤
      1024^k * ((1/8)^m * Real.sqrt ((1/2)^m)) * (Real.sqrt x * Real.sqrt y) := by
  have e1 : (1024:ℝ)^k = 1024^(k-3) * 1024^3 := by rw [← pow_add]; congr 1; omega
  have e2 : (1024:ℝ)^k = 1024^(k-m) * 1024^m := by rw [← pow_add]; congr 1; omega
  have e3 : (2:ℝ)^k = 2^(k-3) * 2^3 := by rw [← pow_add]; congr 1; omega
  have e4 : (2:ℝ)^k = 2^(k-m) * 2^m := by rw [← pow_add]; congr 1; omega
  have e5 : (2:ℝ)^(k-m) / 2^(k-3) = 2^3 / 2^m := by
    rw [div_eq_div_iff (by positivity) (by positivity),← e4,e3]
    ring
  have e6 : (16:ℝ)^m / 1024^m = (1/8)^m * (1/8)^m := by
    rw [← div_pow,← mul_pow]
    norm_num
  have h : (16^3 * 1024^(k-3) * x) * ((16^m * 1024^(k-m) * y) * (2^(k-m) / 2^(k-3))) =
      (1024^k * (1/8)^m)^2 * (1/2)^m * (x * y) * (1/32768) := by
    have e7 : (1024:ℝ)^(k-3) = 1024^k / 1024^3 := by rw [e1]; field_simp
    have e8 : (1024:ℝ)^(k-m) = 1024^k / 1024^m := by rw [e2]; field_simp
    have e9 : (1/2:ℝ)^m = 1 / 2^m := by rw [div_pow,one_pow]
    rw [e5,e7,e8,e9]
    calc _ = 1024^k * 1024^k * (16^m / 1024^m) * (x * y) * (1/2^m) * (1/32768) := by
          field_simp
          norm_num
          ring
      _ = _ := by rw [e6]; ring
  rw [h]
  have h1 : Real.sqrt ((1024^k * (1/8)^m)^2 * (1/2)^m * (x * y)) =
      1024^k * ((1/8)^m * Real.sqrt ((1/2)^m)) * (Real.sqrt x * Real.sqrt y) := by
    rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity),Real.sqrt_mul hx]
    ring
  rw [← h1]
  refine Real.sqrt_le_sqrt (mul_le_of_le_one_right (by positivity) (by norm_num))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth
end
