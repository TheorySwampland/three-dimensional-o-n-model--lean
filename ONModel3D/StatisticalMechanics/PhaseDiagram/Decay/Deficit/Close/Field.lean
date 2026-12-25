module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Close.Sum
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Interface.Stop
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.GaussianDomination

/-! The two blocks and the amplitudes of a slab as readings of a protocol, and the
positivity of their posterior covariances. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit

open MeasureTheory Finset
open QuantumFieldTheory.SpinField
open QuantumFieldTheory.SpinField.Critical (RealTest)
open QuantumFieldTheory.SpinField.OrderedPhase.Radial (Positive)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open Report (Protocol Record Signal Tame)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {φ : RealTest}

theorem component_sq_sum (s : Spin N) : ∑ k, s.val k ^ 2 = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq s.val
  rw [← h,mem_sphere_zero_iff_norm.mp s.property,one_pow]

theorem component_abs_le (s : Spin N) (k : Fin N) : |s.val k| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]
  exact (Finset.single_le_sum (f := fun k => s.val k ^ 2) (fun _ _ => sq_nonneg _)
    (mem_univ k)).trans_eq (component_sq_sum s)

theorem amp_mem (hN : 2 ≤ N.val) (hij : i ≠ j) (x : Site) (σ : SpinConfiguration N) :
    amp i j x σ ∈ Set.Icc (-1:ℝ) 1 := by
  have h1 : (σ x).val i ^ 2 + (σ x).val j ^ 2 ≤ 1 := by
    refine le_trans (le_of_eq (Finset.sum_pair (f := fun k => (σ x).val k ^ 2) hij).symm)
      ((Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans_eq (component_sq_sum (σ x)))
  have hN' : (2:ℝ) ≤ (N:ℕ) := by exact_mod_cast hN
  have h2 : (2:ℝ) / (N:ℕ) ≤ 1 := (div_le_one₀ (by linarith)).mpr hN'
  have h3 : (0:ℝ) ≤ 2 / (N:ℕ) := by positivity
  unfold amp
  constructor <;> nlinarith [sq_nonneg ((σ x).val i),sq_nonneg ((σ x).val j)]

theorem continuous_component (x : Site) (k : Fin N) :
    Continuous fun σ : SpinConfiguration N => (σ x).val k := by fun_prop

theorem signal_amp (hN : 2 ≤ N.val) (hij : i ≠ j) (S : Finset Site) : Signal (signal i j S) where
  measurable x := by
    unfold signal amp
    exact ((((continuous_component x.val i).pow 2).add
      ((continuous_component x.val j).pow 2)).sub continuous_const).measurable
  bounded x σ := abs_le.mpr (amp_mem hN hij x.val σ)

theorem tame_window (hφ : HasCompactSupport (⇑φ)) (k : Fin N) {R : ℕ} (hR : 0 < R) :
    Tame (windowField φ k R) := by
  obtain ⟨S,hS⟩ := OrderedPhase.Flat.exists_sample_finset ⟨(R:ℝ),Nat.cast_pos.mpr hR⟩ (fun _ : Unit => φ)
    fun _ => hφ
  have he : windowField φ k R = fun σ : SpinConfiguration N =>
      ∑ x ∈ S, φ (latticePoint ((R:ℝ)⁻¹) x) * (σ x).val k := by
    funext σ
    exact tsum_eq_sum fun x hx => by
      have hp : latticePoint ((R:ℝ)⁻¹) x =
          OrderedPhase.samplePoint ⟨(R:ℝ),Nat.cast_pos.mpr hR⟩ x :=
        funext fun _ => (div_eq_inv_mul _ _).symm
      rw [hp,hS () x hx,zero_mul]
  rw [he]
  refine ⟨(continuous_finsetSum _ fun x _ =>
    continuous_const.mul (continuous_component x k)).measurable,
      ∑ x ∈ S, |φ (latticePoint ((R:ℝ)⁻¹) x)|,fun σ => ?_⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (component_abs_le _ _)

theorem tame_sum {Ω I : Type} [MeasurableSpace Ω] (s : Finset I) {F : I → Ω → ℝ}
    (h : ∀ k ∈ s, Tame (F k)) : Tame fun ω => ∑ k ∈ s, F k ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Report.tame_const 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    obtain ⟨m,B,hB⟩ := h a (mem_insert_self a s)
    obtain ⟨m',B',hB'⟩ := ih fun k hk => h k (mem_insert_of_mem hk)
    exact ⟨m.add m',B + B',fun ω => (abs_add_le _ _).trans (add_le_add (hB ω) (hB' ω))⟩

theorem tame_blocks (hφ : HasCompactSupport (⇑φ)) {R : ℕ} (hR : 0 < R) (a : Fin 2) :
    Tame (blocks φ i j R a) := by
  have h (k : Fin N) : Tame fun σ => windowField φ k R σ ^ 2 := by
    simpa only [sq] using (tame_window hφ k hR).mul (tame_window hφ k hR)
  have h2 := tame_sum ({k | k ≠ i ∧ k ≠ j} : Finset (Fin N)) (F := fun k σ =>
    windowField φ k R σ ^ 2) fun k _ => h k
  fin_cases a
  · obtain ⟨m,B,hB⟩ := h i
    obtain ⟨m',B',hB'⟩ := h j
    exact ⟨m.add m',B + B',fun ω => (abs_add_le _ _).trans (add_le_add (hB ω) (hB' ω))⟩
  · obtain ⟨m,B,hB⟩ := h2
    exact ⟨m.neg,B,fun ω => (abs_neg _).trans_le (hB ω)⟩

theorem cov_nonneg (hN : 2 ≤ N.val) (hij : i ≠ j) {S : Finset Site} {K : ℕ}
    (P : Protocol ↥S K) {F H : SpinConfiguration N → ℝ} (hF : Tame F) (hH : Tame H)
    (hp : ∀ (A : Finset Site) (w : Site → ℝ → ℝ), (∀ x, Continuous (w x)) →
      (∀ x, ∀ u ∈ Set.Icc (-1:ℝ) 1, 0 < w x u) →
        Positive ν.toMeasure (fun σ => ∏ x ∈ A, w x (amp i j x σ)) F H) (k : ℕ) (ξ : Record K) :
    0 ≤ P.cov (signal i j S) ν.toMeasure k F H ξ := by
  classical
  refine Report.Correlated.cov_nonneg (fun A w hw hw' => ?_)
    ((signal_amp hN hij S).regular ν.toMeasure) hF.integrable hH.integrable
    (hF.mul hH).integrable P k ξ
  have h := hp (A.map (Function.Embedding.subtype _))
    (fun x => if h : x ∈ S then w ⟨x,h⟩ else fun _ => 1) (fun x => by
      split_ifs with h
      · exact hw _
      · exact continuous_const) fun x u hu => by
      split_ifs with h
      · exact hw' ⟨x,h⟩ u hu
      · exact one_pos
  have e : (fun σ : SpinConfiguration N => ∏ x ∈ A.map (Function.Embedding.subtype _),
      (if h : x ∈ S then w ⟨x,h⟩ else fun _ => 1) (amp i j x σ)) =
        fun σ => ∏ x ∈ A, w x (signal i j S x σ) := by
    funext σ
    rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [Function.Embedding.subtype_apply,dite_eq_left x.property]
    rfl
  rwa [e] at h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit
end
