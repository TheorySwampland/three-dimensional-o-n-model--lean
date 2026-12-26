module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Correction.Band
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Correction.Result

/-! On a good record the same posterior budget controls all kept densities and
all exceptional low blocks. Only the lower bound on the mass is needed here. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Correction

open Finset MeasureTheory Report Table.Partition Deficit.Subspace

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {i j : Fin N} {A C B s w : ℝ} {p : ℤ} {R r K l n b : ℕ}
    {P : Protocol ↥(slab s w R) K}
    {ξ : Record K} {h : SpinConfiguration N → ℝ} {ζ : Record K → SpinConfiguration N → ℝ}

theorem dense_appell (hset : Setting β ν i j) (hY : 1 ≤ unit i j ν R)
    (hh : Region s w A R r p) (hz : Prior i j ν A C R r)
    (hs : Screened P (signal i j _) (past N p) b ζ) (hl : l ≤ b) (hn : 1 ≤ n)
    (hd : Density P (signal i j _) ν.toMeasure l ξ ζ h)
    (hb : budget P i j ν A R r n p l ξ ≤ (r:ℝ)^B) (hB : 0 ≤ B) :
    Appell (ahead (slab s w R) A R r p) R (state ν.toMeasure)
      (denseMean P (signal i j _) ν.toMeasure l ξ h) (signalAt i j ν R)
        ((r:ℝ)^(12*C+B+8)) := by
  intro J _ _ h₃ X hx t u hu hu' a hi
  let q := signal i j (slab s w R)
  let G := fun _ : Record K => h
  let Y := fun x : J → Site => Tensor.appell (state ν.toMeasure) (signalAt i j ν R) x
  let v := after P q ν.toMeasure l ξ h
  have hv : 1/8 ≤ v := hd.mass
  have hv₀ := dense_pos hd
  have hv' : 0 < v := hv₀
  have he : (fun x => denseMean P q ν.toMeasure l ξ h (Y x)) =
      fun x => v⁻¹ * passing P q ν.toMeasure l ξ G (Y x) := by
    funext x
    rw [inv_mul_eq_div]
    rfl
  have hr₀ := zero_lt_one.trans_le hh.order'
  have hr' : (216:ℝ) ≤ r := by exact_mod_cast hh.large
  have hu₀ := (by positivity : (0:ℝ) ≤ 1/R).trans hu
  have h₁ := low_point (ξ := ξ) hset hY hh hz hs hl hn (dense_weight hd) h₃ hx hu hu' a hi
  change rect X (fun x => denseMean P q ν.toMeasure l ξ h (Y x)) ≤ _
  rw [he,rect_mul,abs_of_pos (inv_pos.mpr hv')]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,mul_pow,← Real.rpow_mul_natCast hu₀,show (1/8:ℝ)*((2:ℕ):ℝ) = 1/4 by norm_num]
  have hv₂ : v⁻¹^2 ≤ r := by
    have hv₁ : v⁻¹ ≤ 8 := (inv_le_iff_one_le_mul₀ hv').mpr (by linarith)
    exact (pow_le_pow_left₀ (by positivity) hv₁ _).trans (by linarith)
  refine (mul_le_mul hv₂ h₁ (sq_nonneg _) (Nat.cast_nonneg _)).trans ?_
  rw [← mul_assoc,← mul_assoc,mul_comm (r:ℝ),← Real.rpow_add_one hr₀.ne']
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine (mul_le_mul_of_nonneg_left hb (by positivity :
    0 ≤ (r:ℝ)^(12*C+7+1))).trans ?_
  rw [← Real.rpow_add hr₀,← Real.rpow_mul_natCast hr₀.le]
  refine Real.rpow_le_rpow_of_exponent_le hh.order' ?_
  push_cast
  linarith [hz.positive]

theorem record (hset : Setting β ν i j) (hY : 1 ≤ unit i j ν R)
    (hh : Region s w A R r p) (hz : Prior i j ν A C R r)
    (hs : Screened P (signal i j _) (past N p) b ζ) (hl : l ≤ b) (hn : 1 ≤ n)
    (hd : Density P (signal i j _) ν.toMeasure l ξ ζ h)
    (hb : budget P i j ν A R r n p l ξ ≤ (r:ℝ)^B) (hB : 0 ≤ B) :
    Bands (ahead (slab s w R) A R r p) R (state ν.toMeasure)
      (after P (signal i j _) ν.toMeasure l ξ)
      (denseMean P (signal i j _) ν.toMeasure l ξ h) (signalAt i j ν R)
      ((r:ℝ)^(3*(12*C+B+8)+1)) := by
  have hR := (by norm_num : 1 ≤ 16).trans hh.radius
  have hq := hs.signal.regular ν.toMeasure
  have h₁ := low_budget (ν := ν) (A := A) (r := r) (ξ := ξ) hs hl hn hR
  have h₂ := dense_appell hset hY hh hz hs hl hn hd hb hB
  have h₀ : 1 ≤ budget P i j ν A R r n p l ξ := budget_one hq
  refine bands hset hh h₁ h₂ (dense_linear hd hq
    (fun x => (Mirror.signal_continuous i j ν R x).aestronglyMeasurable)
    (signal_one hset hY)) (dense_one hd) (by positivity) ?_ (by linarith [hz.positive])
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast (by norm_num : 2 ≤ 216).trans hh.large
  refine (mul_le_mul hr' hb (zero_le_one.trans h₀) (Nat.cast_nonneg _)).trans ?_
  rw [mul_comm,← Real.rpow_add_one (zero_lt_one.trans_le hh.order').ne']
  exact Real.rpow_le_rpow_of_exponent_le hh.order' (by linarith [hz.positive])

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Correction
end
