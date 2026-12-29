module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.WallMoment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Trial

/-! For a positive pair the absolute wall prediction is a valid
test. Transfer its small expectation to the inserted law, keeping
any fixed magnetic score on the source side of the wall. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open scoped Topology
open Stress.Fixed.Gap.Report renaming Test → TestBound

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ}
  {h : Realizes ν S p u Q} {D A H : ι → Set Site} {W X : ι → Reading}

theorem Dominates.normalize {μ : ι → Measure Spin} {ρ : ι → FiniteMeasure Spin}
    (hd : Dominates l H μ (fun i => (ρ i).toMeasure)) {m : ℝ} (hm : 0 < m)
    (hr : ∀ᶠ i in l, m ≤ ((ρ i).mass : ℝ)) :
    Dominates l H μ (fun i => (normalizedLaw (ρ i)).toMeasure) := by
  let : Nonempty Spin := nonempty_of_isProbabilityMeasure vacuum
  intro ε hε
  obtain ⟨δ,hδ,hu⟩ := hd _ (mul_pos hm hε)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hr,hu] with i hi he Y hy hs hz
  rw [normalizedLaw,(ρ i).toMeasure_normalize_eq_of_ne_zero (mass_positive (hm.trans_le hi)),
    integral_smul_nnreal_measure,NNReal.smul_def,NNReal.coe_inv,smul_eq_mul]
  exact (inv_mul_lt_iff₀ (hm.trans_le hi)).mpr
    ((he _ hy hs hz).trans_le (mul_le_mul_of_nonneg_right hi hε.le))

theorem Resets.inserted_pair {A D H : Set Site} {X W : Reading} {P : Pair}
    (hr : Resets A H) (hd : D ∩ A ⊆ H) (hp : DependsOn P.source A)
    (hm : 0 < ((fieldMeasure P).mass : ℝ)) (hx : Valid X)
    (ha : DependsOn X A) (hw : TestBound W 1) (hb : DependsOn W D) :
    (∫ σ, X σ * W σ ∂(normalizedLaw (fieldMeasure P)).toMeasure) =
      ∫ σ, X σ * predictOld H W σ ∂(normalizedLaw (fieldMeasure P)).toMeasure := by
  have hu := (unit_valid P).mul hx
  have hs : DependsOn (fun σ => unitSource P σ * X σ) A :=
    fun _ _ he => congrArg₂ (· * ·) (congrArg (· / _) (hp he)) (ha he)
  have ht : TestBound (fun σ => unitSource P σ * X σ) 1 := ⟨hu.1,hu.abs⟩
  rw [normalized_source hm,normalized_source hm]
  simp_rw [← mul_assoc]
  exact congrArg (sourceScale P * ·) (hr.pair hd hu.1 hw.1 hs hb ((ht.mul hw).integrable _))

variable {I : Type*} {t : ℝ} {g : Sheet h l j t I} {P : ι → Pair}

theorem Screen.discards (hs : Screen h l j D H) (hS : IsRawField S)
    (hg : g.On A) (hr : ∀ᶠ i in l, Resets (A i) (H i) ∧ D i ∩ A i ⊆ H i)
    (hp : ∀ᶠ i in l, DependsOn (P i).source (A i) ∧ 0 < ((fieldMeasure (P i)).mass : ℝ))
    (he : Dominates l H (fun _ => vacuum)
      (fun i => (normalizedLaw (fieldMeasure (P i))).toMeasure)) :
    Discards h l j g D (fun i => (normalizedLaw (fieldMeasure (P i))).toMeasure) := by
  intro W hm hb hd hw F
  let Y i := predictOld (H i) (W i)
  have hy (i) : TestBound (Y i) 1 := projected_test _ ⟨hm i,hb i⟩
  have hv (i) : Valid (fun σ => |Y i σ|) :=
    ⟨(hy i).1.abs,fun σ => ⟨abs_nonneg _,(hy i).2 σ⟩⟩
  have hu (i) : DependsOn (fun σ => |Y i σ|) (H i) :=
    fun _ _ h' => congrArg abs (predictOld_on _ _ h')
  refine squeeze_zero_norm' ?_ (he.transfer hv hu (hs.project hS hm hb hd hw))
  filter_upwards [hg.decision F,hr,hp,hd] with i hi hr' hp' hd'
  have hx := g.valid hS F i
  have ht : TestBound (g.score F i) 1 := ⟨hx.1,hx.abs⟩
  rw [Real.norm_eq_abs,hr'.1.inserted_pair hr'.2 hp'.1 hp'.2 hx hi ⟨hm i,hb i⟩ hd']
  refine abs_integral_le_integral_abs.trans
    (integral_mono ((ht.mul (hy i)).integrable _).abs ((hv i).int _) fun σ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hx.abs _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
