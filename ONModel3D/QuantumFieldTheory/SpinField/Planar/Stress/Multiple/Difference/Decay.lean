module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Difference.Row

/-!
# Uniform decay on the largest-index face

An expansion of order equal to the spectator cost plus the number
of slots suffices for an absolutely summable mixed difference.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Difference

open Filter Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Insertion.Radial Fixed.Construction
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a r : ℝ}
    {ι X E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ι → ℝ} {C : ℝ} {d : ℕ} {F : (ι → ℝ) → X → E}

open Summation (UnitBand widths widths_pos widths_le)

theorem width_power {x : ℝ} (ha : 0 < a) (hx : 0 < x) (hle : x ≤ 2*a) (m n d : ℕ) :
    (2 : ℝ) ^ (n * d) * (width x n / (2*a)) ^ ((↑(d + m) : ℝ)) ≤
      (1 / 2 : ℝ) ^ (n * m) := by
  have hu : width x n / (2*a) ≤ (1 / 2 : ℝ) ^ n := by
    rw [width, div_right_comm, div_pow, one_pow]
    exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).mpr hle) (by positivity)
  rw [Real.rpow_natCast]
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg (width_pos hx n).le (by positivity)) hu (d+m))
    (by positivity : (0:ℝ) ≤ 2 ^ (n * d))).trans_eq ?_
  rw [← pow_mul, Nat.mul_add, pow_add, one_div, inv_pow, mul_inv_cancel_left₀ (by positivity)]

variable [Fintype ι]

theorem Rows.face (hr : Rows F K Δ a b C d) (i : ι)
    {s : Finset ℝ} (hs : Controls s K Δ (b i) ((↑(d + Fintype.card ι) : ℝ))) :
    FaceBound (fun _ => s) (sampled F a) i := by
  let L := ((↑(d + Fintype.card ι) : ℝ))
  have hp := (price_pos s.toList L).le
  refine ⟨price s.toList L * C, mul_nonneg hp hr.cost, ?_⟩
  intro n hn hk p
  let w := widths n p.1
  let t := (p.1 i).val
  have ht : 0 < t := hr.positive.trans_le (p.1 i).property.1
  have hle : t ≤ 2*a := (p.1 i).property.2
  have hw : ∀ j, w j ∈ Set.Icc (width a (n i)) (2*a) :=
    fun j => ⟨widths_lower hr.positive hn p.1 j,widths_le hr.positive n p.1 j⟩
  obtain ⟨u,T,hu,hT,he⟩ := hr.row i w (n i) (fun j _ => hw j) p.2
  have hg : ∀ m, sampled F a (Function.update n i m) p = (T ∘ u) (width t m) := by
    intro m
    rw [sampled, Summation.widths_update n i m p.1 p.1 (fun _ _ => rfl)]
    exact he _ (width_pos ht _) ((by simpa using width_le ht.le (Nat.zero_le m) :
      width t m ≤ t).trans hle)
  have hk' : s.card ≤ n i := hk
  have hsample := sample i s.toList (sampled F a) n p t (T ∘ u) hg
    (by simpa using hk')
  have hsize := (width_le ht.le hk').trans hle
  have hnorm := hs.measure hu T (width_pos ht (n i)) hsize
  have hq := width_power hr.positive ht hle (Fintype.card ι) (n i) d
  change ‖Summation.applyList (factors i s.toList) (sampled F a) n p‖ ≤ _
  rw [hsample]
  refine hnorm.trans ?_
  let R := (width t (n i) / (2*a)) ^ L
  have hR : 0 ≤ R := Real.rpow_nonneg (div_nonneg (width_pos ht _).le hu.positive.le) _
  have hC := hr.cost
  calc
    _ = price s.toList L * ((‖T‖ * ‖u (2*a)‖) * R) := by dsimp [L,R]; ring
    _ ≤ price s.toList L * ((C * 2 ^ (n i * d)) * R) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT hR) hp
    _ = price s.toList L * C * ((2:ℝ) ^ (n i * d) * R) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hq (mul_nonneg hp hC)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Difference
end
