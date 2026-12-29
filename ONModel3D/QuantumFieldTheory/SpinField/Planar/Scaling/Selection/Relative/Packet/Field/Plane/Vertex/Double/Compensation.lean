module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Projection.Pair
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Tactic.Ring

/-! The mixed-side correction replaces a probability row by a
hole-exterior approximation at a quadratic cost. Only the
approximant and the insertion need to be read on the positive side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open MeasureTheory
open Recovery.Separation.Boundary (Markov)
open scoped ENNReal RealInnerProductSpace

variable {Ω ι : Type*} [Fintype ι] {U V J : MeasurableSpace Ω}
    [m : MeasurableSpace Ω] {μ : Measure Ω}

def ProbabilityRow (a : ι → ℝ) : Prop := (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1

def rowPair (M : ι → ι → ℝ) (a b : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, a i * M i j * b j

def correctedPair (M : ι → ι → ℝ) (a b : ι → ℝ) : ℝ :=
  2 * rowPair M a b - rowPair M b b

theorem rowPair_abs (M : ι → ι → ℝ) (hM : ∀ i j, |M i j| ≤ 1) (a b : ι → ℝ) :
    |rowPair M a b| ≤ (∑ i, |a i|) * (∑ j, |b j|) := by
  unfold rowPair
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs ..).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul,abs_mul]
  have hh := mul_le_mul_of_nonneg_left (hM i j) (abs_nonneg (a i))
  rw [mul_one] at hh
  exact mul_le_mul_of_nonneg_right hh (abs_nonneg (b j))

theorem corrected_abs (M : ι → ι → ℝ) (hM : ∀ i j, |M i j| ≤ 1)
    {a b : ι → ℝ} (ha : ProbabilityRow a) (hb : ProbabilityRow b) :
    |correctedPair M a b| ≤ 3 := by
  have ha' : ∑ i, |a i| = 1 := by simpa only [abs_of_nonneg (ha.1 _)] using ha.2
  have hb' : ∑ i, |b i| = 1 := by simpa only [abs_of_nonneg (hb.1 _)] using hb.2
  have h₁ := rowPair_abs M hM a b
  have h₂ := rowPair_abs M hM b b
  rw [ha',hb',one_mul] at h₁
  rw [hb',one_mul] at h₂
  rw [correctedPair]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  linarith only [h₁,h₂]

private theorem quadratic_error (M : ι → ι → ℝ) (hM : ∀ i j, M i j = M j i) (a b : ι → ℝ) :
    rowPair M a a - correctedPair M a b = rowPair M (a-b) (a-b) := by
  have hsym : rowPair M b a = rowPair M a b := by
    unfold rowPair
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hM j i]; ring
  have he : rowPair M (a-b) (a-b) =
      rowPair M a a - rowPair M a b - (rowPair M b a - rowPair M b b) := by
    simp_rw [rowPair, Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
  rw [he,hsym,correctedPair]
  ring

variable [IsProbabilityMeasure μ] {e f : Ω → ι → ℝ}

private theorem rowCoordinate (he : ∀ᵐ ω ∂μ, ProbabilityRow (e ω))
    (hm : ∀ i, AEStronglyMeasurable (fun ω => e ω i) μ) (i : ι) (p : ℝ≥0∞) :
    MemLp (fun ω => e ω i) p μ := by
  refine MemLp.of_bound (hm i) 1 ?_
  filter_upwards [he] with ω hw
  have hn := hw.1 i
  have hu : e ω i ≤ 1 :=
    (Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)).trans_eq hw.2
  simpa only [Real.norm_of_nonneg hn] using hu

def predictedRow (μ : Measure[m] Ω) (J : MeasurableSpace Ω) (e : Ω → ι → ℝ) (ω : Ω) (i : ι) :=
  μ[fun y => e y i | J] ω

theorem predicted_simplex (hJ : J ≤ m)
    (he : ∀ᵐ ω ∂μ, ProbabilityRow (e ω))
    (hm : ∀ i, AEStronglyMeasurable (fun ω => e ω i) μ) :
    ∀ᵐ ω ∂μ, ProbabilityRow (predictedRow μ J e ω) := by
  have hn (i : ι) : 0 ≤ᵐ[μ] fun ω => e ω i := he.mono fun _ hw => hw.1 i
  have hp : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ predictedRow μ J e ω i :=
    ae_all_iff.mpr fun i => condExp_nonneg (m := J) (hn i)
  have hi (i : ι) : Integrable (fun ω => e ω i) μ := (rowCoordinate he hm i 1).integrable le_rfl
  have hs : (∑ i, fun ω => e ω i) =ᵐ[μ] fun _ => (1:ℝ) := by
    filter_upwards [he] with ω hw
    simpa [Finset.sum_apply] using hw.2
  have hcond := (condExp_finsetSum (fun i _ => hi i) J).symm.trans (condExp_congr_ae (m := J) hs)
  rw [condExp_const hJ 1] at hcond
  filter_upwards [hp,hcond] with ω hw hs
  exact ⟨hw,by simpa [predictedRow,Finset.sum_apply] using hs⟩

private theorem replace_side (h : Markov μ V U J) {E F : Ω → ℝ}
    (he : AEStronglyMeasurable[V] E μ) (hf : AEStronglyMeasurable[U] F μ)
    (hE : MemLp E 2 μ) (hF : MemLp F 2 μ) :
    (∫ ω, E ω * F ω ∂μ) = ∫ ω, μ[E | J] ω * F ω ∂μ := by
  let e := hE.toLp E
  let f := hF.toLp F
  have h₁ : ⇑e =ᵐ[μ] E := hE.coeFn_toLp
  have h₂ : ⇑f =ᵐ[μ] F := hF.coeFn_toLp
  have ht := Projection.factor h (he.congr h₁.symm) (hf.congr h₂.symm)
  rw [L2.inner_def,L2.inner_def] at ht
  simp only [Real.inner_apply] at ht
  have h₃ := (Projection.represents h.le e).trans (condExp_congr_ae (m := J) h₁)
  calc
    _ = ∫ ω, e ω * f ω ∂μ := integral_congr_ae (h₁.symm.mul h₂.symm)
    _ = ∫ ω, Projection.operator μ h.le e ω * f ω ∂μ := ht.symm
    _ = _ := integral_congr_ae (h₃.mul h₂)

theorem quadratic_compensation (h : Markov μ V U J)
    (hU : U ≤ m) (hV : V ≤ m)
    (M : ι → ι → ℝ) (hMs : ∀ i j, M i j = M j i)
    (he : ∀ᵐ ω ∂μ, ProbabilityRow (e ω)) (hf : ∀ᵐ ω ∂μ, ProbabilityRow (f ω))
    (hme : ∀ i, AEStronglyMeasurable[V] (fun ω => e ω i) μ)
    (hmf : ∀ i, AEStronglyMeasurable[U] (fun ω => f ω i) μ)
    {Z : Ω → ℝ} (hZ : AEStronglyMeasurable[U] Z μ) (hZp : MemLp Z 2 μ) :
    (∫ ω, Z ω * (rowPair M (predictedRow μ J e ω) (predictedRow μ J e ω) -
      correctedPair M (e ω) (f ω)) ∂μ) =
      ∫ ω, Z ω * rowPair M (predictedRow μ J e ω-f ω) (predictedRow μ J e ω-f ω) ∂μ := by
  let a := predictedRow μ J e
  have ha := predicted_simplex h.le he (fun i => (hme i).mono hV)
  have hma (i : ι) : AEStronglyMeasurable (fun ω => a ω i) μ :=
    stronglyMeasurable_condExp.aestronglyMeasurable.mono h.le
  have hE (i : ι) (p : ℝ≥0∞) := rowCoordinate he (fun j => (hme j).mono hV) i p
  have hF (i : ι) (p : ℝ≥0∞) := rowCoordinate hf (fun j => (hmf j).mono hU) i p
  have hA (i : ι) (p : ℝ≥0∞) := rowCoordinate ha hma i p
  have hp (j : ι) : MemLp (fun ω => Z ω * f ω j) 2 μ := hZp.fun_mul (hF j ∞)
  have ht (i j : ι) : (∫ ω, Z ω * (e ω i * M i j * f ω j) ∂μ) =
      ∫ ω, Z ω * (a ω i * M i j * f ω j) ∂μ := by
    have h₀ := replace_side h (hme i) (hZ.mul (hmf j)) (hE i 2) (hp j)
    change (∫ ω, e ω i * (Z ω * f ω j) ∂μ) =
      (∫ ω, a ω i * (Z ω * f ω j) ∂μ) at h₀
    calc
      _ = M i j * ∫ ω, e ω i * (Z ω * f ω j) ∂μ := by
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun _ => by ring)
      _ = M i j * ∫ ω, a ω i * (Z ω * f ω j) ∂μ := congrArg _ h₀
      _ = _ := by
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun _ => by ring)
  have hint {a b : Ω → ι → ℝ}
      (hA : ∀ i, MemLp (fun ω => a ω i) ∞ μ) (hB : ∀ i, MemLp (fun ω => b ω i) ∞ μ)
      (i j : ι) : Integrable (fun ω => Z ω * (a ω i * M i j * b ω j)) μ := by
    have hh : MemLp (fun ω => a ω i * M i j * b ω j) ∞ μ := by
      have heq : (fun ω => M i j * a ω i * b ω j) =
          (fun ω => a ω i * M i j * b ω j) := funext fun ω => by rw [mul_comm (M i j)]
      rw [← heq]
      exact ((hA i).const_mul (M i j)).fun_mul (hB j)
    have hz : MemLp (fun ω => Z ω * (a ω i * M i j * b ω j)) 2 μ := hZp.fun_mul hh
    exact hz.integrable (by norm_num)
  have hpair {a b : Ω → ι → ℝ}
      (hA : ∀ i, MemLp (fun ω => a ω i) ∞ μ) (hB : ∀ i, MemLp (fun ω => b ω i) ∞ μ) :
      (∫ ω, Z ω * rowPair M (a ω) (b ω) ∂μ) =
        ∑ i, ∑ j, ∫ ω, Z ω * (a ω i * M i j * b ω j) ∂μ := by
    simp only [rowPair,Finset.mul_sum]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hint hA hB i j)]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hint hA hB i j
  have hpair_int {a b : Ω → ι → ℝ}
      (hA : ∀ i, MemLp (fun ω => a ω i) ∞ μ) (hB : ∀ i, MemLp (fun ω => b ω i) ∞ μ) :
      Integrable (fun ω => Z ω * rowPair M (a ω) (b ω)) μ := by
    simp only [rowPair,Finset.mul_sum]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint hA hB i j
  have hmixed : (∫ ω, Z ω * rowPair M (e ω) (f ω) ∂μ) =
      ∫ ω, Z ω * rowPair M (a ω) (f ω) ∂μ := by
    rw [hpair (fun i => hE i ∞) (fun i => hF i ∞),hpair (fun i => hA i ∞) (fun i => hF i ∞)]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ht i j
  have hdiff (b : Ω → ι → ℝ) (hb : ∀ i, MemLp (fun ω => b ω i) ∞ μ) :
      (∫ ω, Z ω * (rowPair M (a ω) (a ω) - correctedPair M (b ω) (f ω)) ∂μ) =
      (∫ ω, Z ω * rowPair M (a ω) (a ω) ∂μ) -
        (2 * (∫ ω, Z ω * rowPair M (b ω) (f ω) ∂μ) -
          ∫ ω, Z ω * rowPair M (f ω) (f ω) ∂μ) := by
    simp_rw [correctedPair,mul_sub,show ∀ x y : ℝ, x * (2*y) = 2*(x*y) from fun _ _ => by ring]
    let a₁ (ω : Ω) := Z ω * rowPair M (a ω) (a ω)
    let a₂ (ω : Ω) := Z ω * rowPair M (b ω) (f ω)
    let a₃ (ω : Ω) := Z ω * rowPair M (f ω) (f ω)
    let a₂' (ω : Ω) := 2 * a₂ ω
    have h₁ : Integrable a₁ μ := hpair_int (fun i => hA i ∞) (fun i => hA i ∞)
    have h₂ : Integrable a₂ μ := hpair_int hb (fun i => hF i ∞)
    have h₃ : Integrable a₃ μ := hpair_int (fun i => hF i ∞) (fun i => hF i ∞)
    have h₂' : Integrable a₂' μ := h₂.const_mul 2
    change (∫ ω, (a₁ - (a₂' - a₃)) ω ∂μ) =
      (∫ ω, a₁ ω ∂μ) - (2 * (∫ ω, a₂ ω ∂μ) - ∫ ω, a₃ ω ∂μ)
    refine (integral_sub h₁ (h₂'.sub h₃)).trans ?_
    apply congrArg ((∫ ω, a₁ ω ∂μ) - ·)
    exact (integral_sub h₂' h₃).trans (congrArg (· - ∫ ω, a₃ ω ∂μ) (integral_const_mul 2 a₂))
  change (∫ ω, Z ω * (rowPair M (a ω) (a ω) - correctedPair M (e ω) (f ω)) ∂μ) = _
  rw [hdiff e (fun i => hE i ∞),hmixed,← hdiff a (fun i => hA i ∞)]
  exact integral_congr_ae (.of_forall fun ω => congrArg (Z ω * ·) (quadratic_error M hMs (a ω) (f ω)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
