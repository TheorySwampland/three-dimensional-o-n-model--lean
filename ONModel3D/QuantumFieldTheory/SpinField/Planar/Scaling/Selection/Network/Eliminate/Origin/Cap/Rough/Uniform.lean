module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Rough.Reading

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap

open Critical MeasureTheory NonGaussian Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Multiple.Expansion.Window (Block Table)
open Stress.Fixed.Gap.Report (Outside)
open Point.Trim (sample sample_continuous)
open Recovery.Strong.Mesh (field)
open QFTInfra.Foundation

local notation "Ω" => SpinConfiguration 2
variable {S : LatticeFamily} {z : Spacing → Spacing} {a : Spacing} {R : ℝ} {r : ℕ}
    {ι : Type} [Fintype ι] {A : Table ι}

open Filter

variable {ν : ProbabilityMeasure Ω} {g : RealTest}

private def major (g : RealTest) (n : ℕ) : Fin (n+n) → SpinTest 2 :=
  fun _ => componentTest (N := 2) 0 g

private theorem block_abs (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    {q : ProbabilityMeasure Ω} (hq : Outside q r)
    (ha : 16 * (a.val * (r : ℝ)) < R) (hg : HasCompactSupport ⇑g)
    (b : Block) (hb : b.compact) (hout : ∀ j y, y ∈ tsupport ⇑(b.f j) → R < radius y)
    (hdom : ∀ j y, |b.f j y| ≤ g y) :
    ∫ σ, |sample S z a b σ| ∂q.toMeasure ≤
      Real.sqrt (mixedMoment (law ν S z a) (major g b.n)) := by
  let d := b.join b
  have hd : d.compact := Block.compact_join hb hb
  have hdo (j : Fin d.n) (y : Point 2) (hy : y ∈ tsupport ⇑(d.f j)) : R < radius y := by
    change Fin (b.n + b.n) at j
    refine Fin.addCases (fun k hk => ?_) (fun k hk => ?_) j hy
    · exact hout k y (by simpa only [d, Block.join, Fin.append_left] using hk)
    · exact hout k y (by simpa only [d, Block.join, Fin.append_right] using hk)
  have hdd (j : Fin d.n) (y : Point 2) : |d.f j y| ≤ g y := by
    change Fin (b.n + b.n) at j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simpa only [d, Block.join, Fin.append_left] using hdom k y
    · simpa only [d, Block.join, Fin.append_right] using hdom k y
  have h := comparison hν hS (.inl hq) z ha d hd hdo (fun _ => hg) hdd
  have he (σ : Ω) : sample S z a d σ = sample S z a b σ ^ 2 := by
    simp only [d, sample, Block.value_join, pow_two]
  simp only [he] at h
  exact (abs_mean q (sample_continuous hS a hb)).trans (Real.sqrt_le_sqrt h)

private theorem estimate_read (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    {q : ProbabilityMeasure Ω} (hq : Outside q r)
    (ha : 16 * (a.val * (r : ℝ)) < R) (hg : HasCompactSupport ⇑g)
    (hA : A.compact) (hout : ∀ i j y, y ∈ tsupport ⇑((A.term i).f j) → R < radius y)
    (hdom : ∀ i j y, |(A.term i).f j y| ≤ g y) :
    ∫ σ, |read S z a A σ| ∂q.toMeasure ≤
      ∑ j, |A.coeff j| * Real.sqrt (mixedMoment (law ν S z a) (major g (A.term j).n)) := by
  let F := fun i σ => |A.coeff i| * |sample S z a (A.term i) σ|
  have hi (i) : Integrable (F i) q.toMeasure :=
    (continuous_const.mul (sample_continuous hS a (hA i)).abs).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have h := (IsBoundedObservable.of_continuous
    (continuous_read (z := z) (a := a) hS hA)).integrable q
  refine (integral_mono h.abs (integrable_finsetSum Finset.univ fun j _ => hi j) ?_).trans ?_
  · intro σ
    exact (Finset.abs_sum_le_sum_abs (fun j => A.coeff j * sample S z a (A.term j) σ) Finset.univ).trans_eq (Finset.sum_congr rfl fun i _ => abs_mul _ _)
  rw [integral_finsetSum _ fun j _ => hi j]
  apply Finset.sum_le_sum
  intro i _
  unfold F
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (block_abs hν hS hq ha hg (A.term i)
    (hA i) (hout i) (hdom i)) (abs_nonneg _)

/-- A common compact envelope controls the true exterior mean
uniformly in all window placements of a fixed polynomial. -/
theorem uniform {a : ℕ → Spacing} {r : ℕ → ℕ} {μ : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : HasFieldLimit atTop (fun i => law ν S z (a i)) μ)
    (ha : ∀ᶠ i in atTop, 16 * ((a i).val * (r i : ℝ)) < R)
    (A : Table ι) (hg : HasCompactSupport ⇑g) :
    ∃ b ≥ (0:ℝ), ∀ᶠ i in atTop, ∀ q, Outside q (r i) →
      ∀ B : Table ι, B.compact → (∀ j, B.coeff j = A.coeff j) →
      (∀ j, (B.term j).n = (A.term j).n) →
      (∀ j k y, y ∈ tsupport ⇑((B.term j).f k) → R < radius y) →
      (∀ j k y, |(B.term j).f k y| ≤ g y) →
      ∫ σ, |read S z (a i) B σ| ∂q.toMeasure ≤ b := by
  let cost := fun (η : FieldLaw 2) => ∑ j, |A.coeff j| *
    Real.sqrt (mixedMoment η (major g (A.term j).n))
  have ht : Tendsto (fun i => cost (law ν S z (a i))) atTop (nhds (cost μ)) :=
    tendsto_finsetSum _ fun j _ => (((hl.2 _ (major g (A.term j).n)).2.2).sqrt.const_mul _)
  refine ⟨|cost μ|+1, by positivity, ?_⟩
  filter_upwards [ha, ht.eventually_le_const ((le_abs_self _).trans_lt (lt_add_one _))]
    with i hi hc q hq B hB hb hn hf hd
  refine (estimate_read hν hS hq hi hg hB hf hd).trans ?_
  refine le_trans (le_of_eq ?_) hc
  apply Finset.sum_congr rfl
  intro j _
  rw [hb]
  exact congrArg (fun k => |A.coeff j| * Real.sqrt (mixedMoment
    (law ν S z (a i)) (major g k))) (hn j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap
end
