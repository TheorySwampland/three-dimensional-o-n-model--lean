module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past.Select
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Frequency
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Sort

/-! Pass from the square sums for individual offsets to the point norms of all row outputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past

open Finset MeasureTheory Cumulant

variable {r k q n R g : ℕ} {D U : Finset (Fin r)} {o : Site} {d : Fin r → ℕ}
  {H : Fin r → Site → Site → ℝ} {b β ρ : ℝ} {p : ℤ} {x z : Fin r → Site}
  {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

open Table.Partition (size size_sum size_mono size_const_mul)

theorem offsets (hs : Stencil o D d k b H) {A : ℝ} (ha : 0 ≤ A)
    (X : Finset (Fin r → Site)) (F : (Fin r → Site) → (Fin r → Site) → ℝ)
    (hv : ∀ z ∈ choices d, ∑ x ∈ X, mixed D (F x) x z ^ 2 ≤ A^2) :
    √(∑ x ∈ X, rows (fun _ => o) d H (F x) x ^ 2) ≤ (1 + 27 * max 1 b)^r * A := by
  let W := fun z (x : ↥X) => coefficient H x.val z * mixed D (F x.val) x.val z
  have hw (z) (hz : z ∈ choices d) : size (W z) ≤ fees d b z * A := by
    have hh : size (fun x : ↥X => |mixed D (F x.val) x.val z|) ≤ A := by
      have ht := hv z hz
      rw [← sum_attach] at ht
      simp only [size,sq_abs]
      exact Real.sqrt_le_iff.mpr ⟨ha,ht⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (fees_nonneg d b z))
    rw [← size_const_mul (fees_nonneg d b z)]
    exact size_mono fun x => (abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_right (hs.product x.val z) (abs_nonneg _))
  simp only [hs.action]
  rw [← sum_attach X]
  refine (size_sum (choices d) W).trans ((sum_le_sum hw).trans ?_)
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (fees_sum hs.side) ha

open Terminal (pointNorm)
open Mirror.Small (prediction)

theorem point_norm (h : Setting β ν i j) (hρ₀ : 1 ≤ ρ) (hρ : ρ ≤ 1.0001)
    (C₀ : ℝ) (q : ℕ) (hq : 2 ≤ q) :
    ∃ n₀ : ℕ, 15 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ R : ℕ, 1 ≤ R → IsRecord (double i j ν) ρ C₀ R →
      ∀ g : ℕ, 1 ≤ g → g ≤ R → (R:ℝ)/g ≤ n → ∀ p : ℤ, ∀ r ≥ 1,
        (26+q)*r*q ≤ n → ∀ (D : Finset (Fin r)) (d : Fin r → ℕ) (o : Site) k b H,
        Stencil o D d k b H → (∀ i ∈ D, 8*d i ≤ g) →
          pointNorm ν q (fun _ => front₀ p g R R) (prediction i j ν R p (fun _ => o) d H) ≤
            (1+27*max 1 b)^r * ((n:ℝ)^(total q*r) * rate D R d (1/32000000)) := by
  obtain ⟨n₀,hn₀,hx⟩ := sum_box h hρ₀ hρ C₀ q hq
  refine ⟨n₀,hn₀,fun n hn R hR hr g hg hl hv p r hr' hm D d o k b H hs hd => ?_⟩
  choose Z hz he using select_row i j ν R p (fun _ => o) d H hq
  have hh := hx n hn R hR hr g hg hl hv p r hr' hm D d
  have hp := rate_nonneg (D := D) (d := d) (θ := 1/32000000) (Nat.cast_nonneg (α := ℝ) R)
  unfold pointNorm
  unfold root at he
  simp only [he]
  exact offsets hs (by positivity) (sitesIn r p g R) (fun x => tested i j ν R (Z x))
    fun z h' => hh z (fun a ha => ⟨hs.side a,hd a ha⟩) h' Z hz

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past
end
