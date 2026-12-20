module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Euclidean
public import NonzeroQFT.SelectionPlateau

/-! Positive reflected pairings on a common sequence of record meshes.
The two supports are separated, so this estimate detects noncontact mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (selectionSlab latticePoint reflectTest reflectTest_apply exists_selection_plateau)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {F : Spacing → SpinConfiguration N → Field N} {hg : ∀ x, 0 ≤ spinTwoPoint ν x}

/-- Keep only the base sites in A and the displacements in B. No
infinite sum over pairs has to be interchanged with the spin integral. -/
theorem pair_lower_of_plateau (hs : IsSpinSymmetric ν) (ht : IsTranslationInvariant ν)
    (hF : IsLatticeField (varianceUnit ν hg) F) (a : Spacing) (i : Fin N) (f g : RealTest)
    (hf : ∀ x, 0 ≤ f x) (hp : ∀ x, 0 ≤ g x) (A B : Finset Site)
    (hone : ∀ x ∈ A, ∀ d ∈ B, 1 ≤ f (latticePoint a.val x) * g (latticePoint a.val (x+d))) :
    (amplitude ν (meshRadius a))^2 * ((A.card : ℝ) * ∑ d ∈ B, spinTwoPoint ν d) / (N : ℝ) ≤
      ∫ σ, F a σ (componentTest i f) * F a σ (componentTest i g) ∂ν.toMeasure := by
  let P (x y : Site) := sampleCoeff ν a f x * sampleCoeff ν a g y * spinTwoPoint ν (y-x)
  have hα := (amplitude_pos hg (meshRadius_pos a)).le
  have hP (x y : Site) : 0 ≤ P x y := mul_nonneg
    (mul_nonneg (mul_nonneg hα (hf _)) (mul_nonneg hα (hp _))) (hg _)
  apply ge_of_tendsto (tendsto_cutoff_pair hF a i f g)
  filter_upwards [eventually_ge_atTop A,
    eventually_ge_atTop ((A ×ˢ B).image fun p => p.1 + p.2)] with S hA hB
  rw [hs.integral_cutoff_pair ht]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ = ∑ _x ∈ A, (amplitude ν (meshRadius a))^2 * ∑ d ∈ B, spinTwoPoint ν d := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_left_comm]
    _ ≤ ∑ x ∈ A, ∑ y ∈ S, P x y := by
      apply Finset.sum_le_sum
      intro x hx
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum_of_injOn (fun d => x+d)
        (fun _ _ _ _ he => add_left_cancel he) ?_ ?_ (fun y _ _ => hP x y)
      · intro y hy
        obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hy
        exact hB (Finset.mem_image.mpr ⟨(x,d),Finset.mem_product.mpr ⟨hx,hd⟩,rfl⟩)
      · intro d hd
        unfold P sampleCoeff
        rw [add_sub_cancel_left, mul_mul_mul_comm (amplitude ν _) _ (amplitude ν _), ← sq]
        exact mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right (sq_nonneg _) (hone x hx d hd)) (hg _)
    _ ≤ ∑ x ∈ S, ∑ y ∈ S, P x y :=
      Finset.sum_le_sum_of_subset_of_nonneg hA fun x _ _ => Finset.sum_nonneg fun y _ => hP x y

/-- The reflected test and its lower constant are fixed before selecting
the lattice radius and the internal component. -/
theorem exists_reflected_probe (hs : IsSpinSymmetric ν) (ht : IsTranslationInvariant ν)
    (hF : IsLatticeField (varianceUnit ν hg) F) (hc : HasCubicTwoPoint ν) :
    ∃ (f : RealTest) (c : ℝ), HasCompactSupport (f : Point 2 → ℝ) ∧
      tsupport (f : Point 2 → ℝ) ⊆ {x | 0 < x 0} ∧ 0 < c ∧
      ∀ n : ℕ, ∀ hn : 16 ≤ n, susceptibility ν (n/2) ≤ (3/4) * susceptibility ν n →
        ∀ i : Fin N, let a := reciprocal n (by omega)
        c ≤ ∫ σ, F a σ (componentTest i (reflectTest f)) * F a σ (componentTest i f)
          ∂ν.toMeasure := by
  obtain ⟨f,hfc,hft,hfn,b,hb,hgeom⟩ := exists_selection_plateau
  refine ⟨f,b / 24 / (N : ℝ),hfc,hft,by positivity,fun n hn hd i => ?_⟩
  have hn0 : 0 < n := by omega
  let a := reciprocal n hn0
  obtain ⟨A,hcard,hone⟩ := hgeom n hn
  have hslab := slab_lower hg hc hd
  have hm := mul_le_mul hcard hslab (div_nonneg (susceptibility_pos hg _).le
    (by norm_num)) (Nat.cast_nonneg _)
  have hlow := pair_lower_of_plateau hs ht hF a i (reflectTest f) f
    (fun x => by rw [reflectTest_apply]; exact hfn _) hfn A (selectionSlab n)
    (fun x hx d hd => hone d (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2 x hx)
  refine le_trans ?_ hlow
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [show meshRadius a = n from meshRadius_reciprocal n hn0]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
  calc
    b / 24 = b / 24 * ((amplitude ν n)^2 * ((n : ℝ)^3 * susceptibility ν n)) := by
      rw [amplitude_sq_mul hg hn0, mul_one]
    _ ≤ (amplitude ν n)^2 * (b * (n : ℝ)^3 * (susceptibility ν n / 24)) := by
      exact le_of_eq (by ring)

/-- A positive one-field OS pairing in each component with a single
probe. The proof is on the selected sequence itself. -/
theorem positive_reflected_limit (hs : IsSpinSymmetric ν) (ht : IsTranslationInvariant ν)
    (hF : IsLatticeField (varianceUnit ν hg) F) (hc : HasCubicTwoPoint ν)
    {r : ℕ → ℕ} (hr : StrictMono r) (hp : ∀ j, 0 < r j)
    (hd : ∀ j, susceptibility ν (r j/2) ≤ (3/4) * susceptibility ν (r j))
    {μ : FieldLaw N}
    (hl : HasFieldLimit atTop (fun j => ν.map (F (reciprocal (r j) (hp j)))) μ) :
    ∃ f : RealTest, HasCompactSupport (f : Point 2 → ℝ) ∧
      tsupport (f : Point 2 → ℝ) ⊆ {x | 0 < x 0} ∧
      ∀ i : Fin N, 0 < ∫ ω, ω (componentTest i (reflectTest f)) * ω (componentTest i f)
        ∂μ.toMeasure := by
  obtain ⟨f,c,hfc,hft,hc',hb⟩ := exists_reflected_probe hs ht hF hc
  refine ⟨f,hfc,hft,fun i => ?_⟩
  have hm := (hl.2 2 ![componentTest i (reflectTest f),componentTest i f]).2.2
  simp only [hF.mixedMoment_map] at hm
  simp only [mixedMoment, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hm
  refine hc'.trans_le (ge_of_tendsto hm ?_)
  filter_upwards [hr.tendsto_atTop.eventually (eventually_ge_atTop 16)] with j hj
  exact hb (r j) hj (hd j) i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
