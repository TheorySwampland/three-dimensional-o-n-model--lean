module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Mixing
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Prediction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The compact table and the row agree on separated words at a rate that
depends on the ratio of the radii only. Each factor enters through the
second moment of its own prediction, so it need not be a magnetic leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion

open Critical Finset MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Stress
open Stress.Fixed hiding gibbsAverage gibbsAverage_finite
open Detect (Row gibbsAverage freeCube prediction)
open Dose.Prediction (Clear Apart)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

/-- A continuous local factor with a bound on its predicted second moment. -/
structure Factor (b : ℝ) (F : Observable) (r : ℕ) (A : ℝ) : Prop where
  pos : 0 < r
  nonneg : 0 ≤ A
  continuous : Continuous F
  depends : DependsOn F (box r : Set Site)
  second : ∫ σ, gibbsAverage b (box (r-1)) F σ^2 ∂(freeCube b r).toMeasure ≤ A^2

variable {b A : ℝ} {F : Observable} {r : ℕ}

theorem Factor.bounded (h : Factor b F r A) : IsBoundedObservable F :=
  .of_continuous h.continuous

theorem Factor.wall_continuous (h : Factor b F r A) :
    Continuous (gibbsAverage b (box (r-1)) F) :=
  continuous_update_reading b (box (r-1)) ⟨F,h.continuous⟩

theorem mean_le {X : Observable} (hX : Continuous X) (hA : 0 ≤ A)
    (μ : ProbabilityMeasure (SpinConfiguration 2)) (h : ∫ σ, X σ^2 ∂μ.toMeasure ≤ A^2) :
    ∫ σ, |X σ| ∂μ.toMeasure ≤ A := by
  have hi : Integrable (fun σ => |X σ|) μ.toMeasure :=
    hX.abs.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi' : Integrable (fun σ => X σ^2) μ.toMeasure :=
    (hX.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  by_contra! hn
  have ha := hA.trans_lt hn
  have hm := integral_mono (μ := μ.toMeasure) (hi.const_mul (2 * ∫ σ, |X σ| ∂μ.toMeasure))
    (hi'.add (integrable_const ((∫ σ, |X σ| ∂μ.toMeasure)^2))) fun σ => by
      have := sq_nonneg (|X σ| - ∫ σ, |X σ| ∂μ.toMeasure)
      have hs := sq_abs (X σ)
      change _ * |X σ| ≤ X σ^2 + _
      nlinarith only [this,hs]
  rw [integral_const_mul] at hm
  simp only [Pi.add_apply] at hm
  rw [integral_add hi' (integrable_const _),integral_const,probReal_univ,one_smul] at hm
  nlinarith only [hm,h,hn,ha,hA]

theorem Factor.prediction (h : Factor b F r A) : prediction b F r ≤ A :=
  mean_le h.wall_continuous h.nonneg _ h.second

variable {I : Type} [Fintype I] [DecidableEq I] {z : I → Site} {r : I → ℕ}
    {F : I → Observable} {A : I → ℝ} {V : Finset Site} {C : ℝ} {R L : ℕ}
    {ν μ : ProbabilityMeasure (SpinConfiguration 2)}

omit [DecidableEq I] in
private theorem apart (hz : Clear z r univ) : Apart z r := fun i j hij =>
  lt_of_le_of_lt (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2))
    ((hz i (mem_univ i)).2 j hij)

theorem Interior.factors (h : Interior b V C μ) (hC : 0 ≤ C) (hz : Clear z r univ)
    (hV : ∀ i, move (z i) (box (4 * r i)) ⊆ V) (hF : ∀ i, Factor b (F i) (r i) (A i)) :
    |∫ σ, ∏ i, F i (moveSpin (z i) σ) ∂μ.toMeasure| ≤ ∏ i, C * A i :=
  (h.bound hz hV (fun i => (hF i).bounded) fun i => (hF i).depends).trans
    (prod_le_prod₀ (fun _ _ => mul_nonneg hC (Detect.prediction_nonneg _ _))
      fun i _ => mul_le_mul_of_nonneg_left (hF i).prediction hC)

private theorem word_second (h : Products b V C μ) (hC : 1 ≤ C) (hz : Clear z r univ)
    (hV : ∀ i, move (z i) (box (4 * r i)) ⊆ V) (hF : ∀ i, Factor b (F i) (r i) (A i)) :
    ∫ σ, (∏ i, walls b r F univ i (moveSpin (z i) σ))^2 ∂μ.toMeasure ≤ (∏ i, C * A i)^2 := by
  have hw (i) : walls b r F univ i = gibbsAverage b (box (r i - 1)) (F i) :=
    ite_eq_left (mem_univ i)
  have hc (i) : Continuous (walls b r F univ i) := (hw i).symm ▸ (hF i).wall_continuous
  have hd := walls_depends (b := b) (s := univ) (fun i => (hF i).pos)
    (fun i => (hF i).bounded) (fun i => (hF i).depends)
  have hb := h z r (fun i => (hF i).pos) (apart hz) hV (fun i σ => walls b r F univ i σ^2)
    (fun i => .of_continuous ((hc i).pow 2)) (fun i _ _ he => congrArg (·^2) (hd i he))
  simp only [abs_sq] at hb
  simp only [← prod_pow]
  refine hb.trans (prod_le_prod₀ (fun i _ => mul_nonneg (zero_le_one.trans hC)
    (integral_nonneg fun _ => sq_nonneg _)) fun i _ => ?_)
  rw [hw,mul_pow]
  exact mul_le_mul (le_self_pow₀ hC two_ne_zero) (hF i).second
    (integral_nonneg fun _ => sq_nonneg _) (by positivity)

/-- Comparison of any state with the row of the same temperature. The
constant depends on neither the word nor the temperature. -/
theorem truncate : ∃ C D : ℝ, 1 ≤ C ∧ 0 < D ∧
    (∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Row β ν →
      ∀ V, Interior β V C ν) ∧
    (∀ (ν : ProbabilityMeasure (SpinConfiguration 2)), IsFreeBoundaryState betaChi ν →
      ∀ (T : ℕ → ℝ) (M R : ℕ) (t : ℝ), temperature betaChi T R t ∈ Set.Icc 0 betaChi →
        Interior (temperature betaChi T R t) (box (M*R)) C (Dose.table ν T M R t)) ∧
    ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Row β ν →
      ∀ (μ : ProbabilityMeasure (SpinConfiguration 2)) (R L : ℕ), Interior β (box (4*L)) C μ →
      1 ≤ R → 2 * R ≤ L → ∀ {I : Type} [Fintype I] [DecidableEq I] (z : I → Site)
        (r : I → ℕ) (F : I → Observable) (A : I → ℝ), Clear z r univ →
        (∀ i, move (z i) (box (4 * r i)) ⊆ box R) → (∀ i, Factor β (F i) (r i) (A i)) →
        |(∫ σ, ∏ i, F i (moveSpin (z i) σ) ∂μ.toMeasure) -
          ∫ σ, ∏ i, F i (moveSpin (z i) σ) ∂ν.toMeasure| ≤
          D * (((R : ℝ) / L)^(1/2 : ℝ) * ∏ i, C * A i) := by
  obtain ⟨C,hC,hcube,hrow,htable⟩ := interiors Current.bounded_twist
  obtain ⟨E,hE,hdecay⟩ := decay
  have hC₀ := zero_le_one.trans hC
  refine ⟨C,C * E * 2,hC,by positivity,hrow,htable,?_⟩
  intro β ν hν μ R L hμ hR hL I _ _ z r F A hz hV hF
  let P := ∏ i, C * A i
  have hP : 0 ≤ P := prod_nonneg fun i _ => mul_nonneg hC₀ (hF i).nonneg
  let G : Observable := fun σ => ∏ i, walls β r F univ i (moveSpin (z i) σ)
  have hw (i) : walls β r F univ i = gibbsAverage β (box (r i - 1)) (F i) :=
    ite_eq_left (mem_univ i)
  have hG : Continuous G := continuous_finsetProd _ fun i _ =>
    ((hw i).symm ▸ (hF i).wall_continuous).comp (continuous_shift (z i))
  have hGs : DependsOn G (box R : Set Site) := fun σ τ he => prod_congr rfl fun i _ =>
    walls_depends (b := β) (s := univ) (fun i => (hF i).pos) (fun i => (hF i).bounded)
      (fun i => (hF i).depends) i fun u hu => he _ (hV i ((mem_move _ _).mpr
        (Cut.box_subset (by omega) hu)))
  have hRL : box R ⊆ box (4*L) := Cut.box_subset (by omega)
  have h₁ := (hrow β ν hν (box R)).integral_walls hz hV (fun i => (hF i).bounded)
    (fun i => (hF i).depends) univ
  have h₂ := hμ.integral_walls hz (fun i => (hV i).trans hRL) (fun i => (hF i).bounded)
    (fun i => (hF i).depends) univ
  let m := ∫ σ, G σ ∂ν.toMeasure
  have hsν : ∫ σ, G σ^2 ∂ν.toMeasure ≤ P^2 :=
    word_second (hrow β ν hν (box R)).product hC hz hV hF
  have hsc : ∫ σ, G σ^2 ∂(freeCube β R).toMeasure ≤ P^2 :=
    word_second (hcube β ⟨hν.pos.le,hν.le⟩ R) hC hz
      (fun i => (hV i).trans (Cut.box_subset (by omega))) hF
  have hm : |m| ≤ P := abs_integral_le_integral_abs.trans (mean_le hG hP ν hsν)
  let X : Observable := fun σ => G σ - m
  have hX : Continuous X := hG.sub continuous_const
  have hi (ρ : ProbabilityMeasure (SpinConfiguration 2)) : Integrable G ρ.toMeasure :=
    hG.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hX₂ : ∫ σ, X σ^2 ∂ν.toMeasure ≤ (2*P)^2 := by
    have hi₂ : Integrable (fun σ => G σ^2) ν.toMeasure :=
      (hG.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
    have he : ∫ σ, X σ^2 ∂ν.toMeasure ≤ ∫ σ, (2 * G σ^2 + 2*m^2) ∂ν.toMeasure := integral_mono
      ((hX.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
      ((hi₂.const_mul 2).add (integrable_const (2*m^2))) fun σ => by
        change (G σ - m)^2 ≤ 2 * G σ^2 + 2*m^2
        nlinarith only [sq_nonneg (G σ + m)]
    rw [integral_add (hi₂.const_mul 2) (integrable_const _),integral_const_mul,integral_const,
      probReal_univ,one_smul] at he
    have hm₂ : m^2 ≤ P^2 := sq_le_sq' (abs_le.mp hm).1 (abs_le.mp hm).2
    linarith only [he,hsν,hm₂]
  have hX₁ : prediction β X R ≤ 2*P := by
    refine (Detect.prediction_le_integral hR hX.measurable
      (hX.integrable_of_hasCompactSupport (.of_compactSpace _))).trans ?_
    have he := integral_mono (μ := (freeCube β R).toMeasure)
      (hX.abs.integrable_of_hasCompactSupport (.of_compactSpace _))
      ((hi _).abs.add (integrable_const |m|)) fun σ => abs_sub (G σ) m
    simp only [Pi.add_apply] at he
    rw [integral_add (hi _).abs (integrable_const _),integral_const,probReal_univ,one_smul] at he
    linarith only [he,mean_le hG hP _ hsc,hm]
  have hX₀ : ∫ σ, X σ ∂ν.toMeasure = 0 := by
    unfold X
    rw [integral_sub (hi ν) (integrable_const _),integral_const,probReal_univ,one_smul,sub_self]
  have hXs : DependsOn X (box R : Set Site) := fun _ _ he => congrArg (· - m) (hGs he)
  have hd := hdecay β ν hν R L X (2*P) hR hL (by positivity) hX hXs hX₂ hX₁ hX₀
  have hone := hμ.bound (I := Unit) (z := fun _ => 0) (r := fun _ => L) (F := fun _ => X)
    (fun _ _ => ⟨show 0 < L by omega,fun _ hn => (hn (Subsingleton.elim _ _)).elim⟩)
    (fun _ => by rw [show move (0:Site) (box (4*L)) = box (4*L) from
      Finset.ext fun x => by simpa using mem_move (Λ := box (4*L)) 0 x])
    (fun _ => .of_continuous hX) (fun _ => hXs.mono (coe_subset.mpr (Cut.box_subset (by omega))))
  simp only [univ_unique,prod_singleton] at hone
  have hzero (σ : SpinConfiguration 2) : moveSpin (0:Site) σ = σ := by
    funext x
    exact congrArg σ (zero_add x)
  simp only [hzero] at hone
  have hdiff : (∫ σ, ∏ i, F i (moveSpin (z i) σ) ∂μ.toMeasure) -
      ∫ σ, ∏ i, F i (moveSpin (z i) σ) ∂ν.toMeasure = ∫ σ, X σ ∂μ.toMeasure := by
    rw [h₁,h₂]
    unfold X
    rw [integral_sub (hi μ) (integrable_const _),integral_const,probReal_univ,one_smul]
  rw [hdiff]
  refine hone.trans ((mul_le_mul_of_nonneg_left hd hC₀).trans_eq ?_)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion
end
