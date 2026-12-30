module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Pinch.Wick
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Pinch.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Pinch.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Turn.Cone.Staggered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Row

/-! Spin operators between two transfer steps are bounded by one lattice sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation.Cone.Pinch

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Rotation Stress.Fixed.Construction.Mesh.Rotation.Cone
open Stress.Fixed.Construction.Mesh.Rotation.Cone.Pinch

section

variable {β : ℝ}

open Critical NonGaussian Threshold Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open scoped Topology

open Pairing Finset
open StatisticalMechanics.PhaseDiagram (spinTwoPoint_zero)

variable {ν : Grid.Law} {s n b : ℕ} {t : Fin 3} {C : ℝ}

theorem rate_pos (hν : Row β ν) (hC : 0 < C) (hs : 1 ≤ s) :
    0 < Pinch.rate ν C s :=
  Real.sqrt_pos.mpr (mul_pos (by positivity) (hν.boxDensity_pos hs))

private theorem pair_le_one (hν : Row β ν) (x : Site) :
    twoPoint ν x ≤ 1 := by
  refine (hν.twoPoint_le_axial _ 0).trans ((hν.axial_antitone (Nat.zero_le _)).trans ?_)
  simp [Threshold.axial, Threshold.twoPoint_eq, StatisticalMechanics.PhaseDiagram.spinTwoPoint_zero]

theorem Rows.spin_bound (h : Rows ν C) (hν : Row β ν)
    (hC : 0 < C) (hs : 1 ≤ s) {x : Fin (n+b) → Site}
    (hx : Spaced (n := n) (b := b) t s x) (l : Fin (n+b) → Fin 2) :
    |spinMoment ν l x| ≤ Pinch.rate ν C s ^ n * Pinch.outside (Pinch.rate ν C s) n b ^ b := by
  let A := sameColor l (fun i j => twoPoint ν (x j - x i) / 2)
  have ha (i j) : 0 ≤ A i j ∧ A i j ≤ twoPoint ν (x j - x i) / 2 := by
    have hp := hν.twoPoint_nonneg (x j - x i)
    unfold A sameColor
    split <;> constructor <;> linarith
  have hb (i j) : A i j ≤ 1 :=
    (ha i j).2.trans (by linarith [pair_le_one hν (x j - x i)])
  obtain ⟨h₀,hw⟩ := hν.spinMoment_bound l x
  rw [abs_of_nonneg h₀]
  refine hw.trans (contract (fun i j => (ha i j).1) hb (rate_pos hν hC hs) ?_)
  intro i
  calc
    _ ≤ (∑ j : Fin n, if i = j then 0 else
          twoPoint ν (x (j.castAdd b) - x (i.castAdd b))) / 2 := by
      rw [sum_div]
      refine sum_le_sum fun j _ => ?_
      split
      · norm_num
      · exact (ha _ _).2
    _ ≤ _ := by
      have hp := mul_pos (mul_pos two_pos hC) (hν.boxDensity_pos hs)
      rw [Pinch.rate, Real.sq_sqrt hp.le]
      exact div_le_div_of_nonneg_right (((Spaced.row hx) hν i).trans
        (by linarith only [h s hs n])) zero_le_two

end

section

variable {β : ℝ}

open NonGaussian Threshold
open Filter
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B : H →L[ℂ] H} {v : H} {r d : ℝ}

private theorem tends (hd : 0 < d) (hr : d < r) (b : ℕ) :
    Tendsto (fun k : ℕ => d^(2*k) * Pinch.outside d (2*k) b ^ b / (r^k)^2)
      atTop (𝓝 0) := by
  have hp : 0 < r := hd.trans hr
  have hq : 1 < (r/d)^2 := one_lt_pow₀ ((one_lt_div hd).mpr hr) (by decide)
  let L := 2 * ((b:ℝ)+3) * (1+d⁻¹)
  have hl : 0 < L := by unfold L; positivity
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt b hq).const_mul (L^b)
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun k => ?_) ?_ ht
  · have ho : 0 < Pinch.outside d (2*k) b := by unfold Pinch.outside; positivity
    positivity
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hu : Pinch.outside d (2*k) b ≤ L * k := by
    unfold Pinch.outside L
    push_cast
    rw [mul_right_comm _ (1 + d⁻¹)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) b]
  have h₀ : 0 ≤ Pinch.outside d (2*k) b := by unfold Pinch.outside; positivity
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ hu b) (pow_nonneg hd.le _)) (sq_nonneg _)) ?_
  rw [mul_pow, div_pow, div_pow, pow_mul d 2 k, ← pow_mul r k 2, ← pow_mul r 2 k, Nat.mul_comm k 2]
  apply le_of_eq
  field_simp

private theorem decay (h : IsSelfAdjoint B) (hd : 0 < d) (hr : d < r)
    {b : ℕ} (hc : ∀ k : ℕ,
      ‖⟪v, (B^(2*k)) v⟫_ℂ‖ ≤ d^(2*k) * Pinch.outside d (2*k) b ^ b) : Decays B r v := by
  have hp : 0 < r := hd.trans hr
  have he : Tendsto (fun k : ℕ => (‖(B^k) v‖ / r^k)^2) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => sq_nonneg _) (fun k => ?_) (tends hd hr b)
    rw [div_pow, ← even_power h v k]
    exact div_le_div_of_nonneg_right (hc k) (sq_nonneg _)
  have hb (k : ℕ) : Real.sqrt ((‖(B^k) v‖ / r^k)^2) = ‖(B^k) v‖ / r^k :=
    Real.sqrt_sq (by positivity)
  simpa only [Decays, hb, Real.sqrt_zero] using he.sqrt

variable {ν : Grid.Law} {t : Fin 3} {C : ℝ} {ι : Type*} {V : ι → H}
    {A : ℕ → H →L[ℂ] H}

/-- Whole-layer magnetic insertion, sandwiched between two blocks of
genuine transfer steps. The bound is uniform over all integer lengths. -/
theorem Realizes.norm_le (h : Realizes ν t V A) (hν : Row β ν)
    (hd : Dense (Submodule.span ℂ (Set.range V) : Set H))
    (hA : ∀ s, IsSelfAdjoint (A s)) (hC : 0 < C) (hr : Rows ν C) (s : ℕ) (hs : 1 ≤ s) :
    ‖A s‖ ≤ Real.sqrt (2*C) * Real.sqrt (Threshold.boxDensity ν s) := by
  have hp := rate_pos hν hC hs
  rw [← Real.sqrt_mul (by positivity)]
  change ‖A s‖ ≤ Pinch.rate ν C s
  refine norm_le_of_decay (hA s) hd hp.le (fun a r h' => ?_)
  obtain ⟨b, hb⟩ := h a
  refine decay (hA s) hp h' (b := b) (fun k => ?_)
  obtain ⟨l,x,hx,he⟩ := hb s k hs
  rw [he, Complex.norm_real, Real.norm_eq_abs]
  exact (Rows.spin_bound hr) hν hC hs hx l

end

section

variable {β : ℝ}

open Critical NonGaussian Threshold Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open scoped Topology

open Scaling QFTInfra.Field.CorrelationFunction

variable {ν : Grid.Law} {t : Fin 3} {C : ℝ}

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} {V : ι → H} {T : H →L[ℂ] H} {M : Fin 2 → H →L[ℂ] H}

theorem Rows.magnetic (h : Rows ν C) (hν : Row β ν) (hC : 0 < C)
    (hd : Dense (Submodule.span ℂ (Set.range V) : Set H))
    (hT : IsSelfAdjoint T) (hM : ∀ i, IsSelfAdjoint (M i))
    (hr : ∀ i, Realizes ν t V (fun s => T^s * M i * T^s)) :
    Magnetic ν (Real.sqrt (2*C)) (fun s => T^s) M := by
  have hs (i : Fin 2) (s : ℕ) : IsSelfAdjoint (T^s * M i * T^s) := by
    have he : star (T^s) = T^s := hT.pow s
    have hm : star (M i) = M i := hM i
    rw [IsSelfAdjoint, star_mul, star_mul, he, hm, mul_assoc]
  exact fun i => (Realizes.norm_le (hr i)) hν hd (hs i) hC h

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation.Cone.Pinch
end
