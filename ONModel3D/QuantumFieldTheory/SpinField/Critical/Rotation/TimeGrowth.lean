module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.GapInput

/-! Uniform time growth of point-word insertion orbits, equation (2)
of the ordered-time argument. All old and new points count in the same
separated row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open MeasureTheory Filter QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror)
open scoped InnerProductSpace

variable {N : ℕ+} {M : MomentFamily N} {K : Kernel N} {i : Fin 3}
  {h : Reflected M (coordinateFieldMirror i)} {k l : ℕ}
  {x : Config 2 k} {y : Config 2 l} {t : ℝ}

variable {μ : FieldLaw N}

theorem Spaced.reflected (hx : Spaced i t x) :
    ∀ a b, a ≠ b → t ≤ |mirrorPair i x x a i - mirrorPair i x x b i| := by
  have hl (a : Fin k) : mirrorPair i x x (Fin.castAdd k a) i = -(x a i) := by
    simp [mirrorPair,coordinateFieldMirror]
  have hr (a : Fin k) : mirrorPair i x x (Fin.natAdd k a) i = x a i := by
    rw [mirrorPair,Fin.append_right]
  intro a b
  refine Fin.addCases (fun u => ?_) (fun u => ?_) a
  · refine Fin.addCases (fun v => ?_) (fun v => ?_) b
    · intro he
      rw [hl,hl,neg_sub_neg]
      exact hx.2 v u (fun hv => he (congrArg _ hv.symm))
    · intro _
      rw [hl,hr,abs_sub_comm]
      exact le_trans (by linarith [hx.1 u,hx.1 v]) (le_abs_self _)
  · refine Fin.addCases (fun v => ?_) (fun v => ?_) b
    · intro _
      rw [hr,hl]
      exact le_trans (by linarith [hx.1 u,hx.1 v]) (le_abs_self _)
    · intro he
      rw [hr,hr]
      exact hx.2 u v (fun hu => he (congrArg _ hu))

/-- The separated-smearing estimate survives the common limit at every
configuration with the stated time gap. -/
theorem ChartDensity.gap_bound (hd : ChartDensity M K) (hm : RepresentsMoments μ M)
    (hg : JointGapBound μ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ (m n : ℕ), n = 2*m →
      ∀ (a : Fin n → Fin N) (x : Config 2 n) (i : Fin 3),
      (∀ r s, r ≠ s → t ≤ |x r i - x s i|) →
      |K n a x| ≤ (C * (1+t⁻¹^3) * Real.log (Real.exp 1 + m))^m := by
  obtain ⟨C,hC,hg⟩ := hg
  refine ⟨C,hC,?_⟩
  intro t ht m n he a x i hx
  subst n
  have hu : x ∈ chart (2*m) := by
    refine ⟨i,fun r s hrs => ?_⟩
    by_contra hne
    have := ht.trans_le (hx r s hne)
    simp [show x r i = x s i from hrs] at this
  have hl := hd.product_limit a hu (probes x) _ radius_tendsto
    (Eventually.of_forall (probes_bump x))
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  apply le_of_tendsto hl.norm
  filter_upwards [radius_tendsto.eventually_le_const (show 0 < t/8 by positivity)] with d hd
  rw [moment_product hm,Complex.norm_real,Real.norm_eq_abs]
  exact hg t ht m a (probes x d) x i _ hd (probes_bump x d) hx

theorem PointFamily.time_growth (V : PointFamily h K) (hd : ChartDensity M K)
    (hm : RepresentsMoments μ M) (hg : JointGapBound μ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ (j : Fin N) (u : Start N i),
      Spaced i t u.positions → ∀ n : ℕ,
        ‖V.chain j t u n‖^2 ≤ (C * (1+t⁻¹^3) *
          Real.log (Real.exp 1 + (n:ℝ) + u.length))^(n+u.length) := by
  obtain ⟨C,hC,hb⟩ := hd.gap_bound hm hg
  refine ⟨C,hC,fun t ht j u hu n => ?_⟩
  have hp := u.positive.chain ht n
  have hs := (hu.chain ht n).reflected
  have he := V.gram (chainLabels j n u.labels) (chainLabels j n u.labels) hp hp
  have hv := (inner_self_eq_norm_sq (𝕜 := ℂ) (V.chain j t u n)).symm.trans
    (congrArg Complex.re he)
  rw [Complex.ofReal_re] at hv
  apply hv.trans_le
  apply (le_abs_self _).trans
  simpa only [Nat.cast_add,add_assoc,mirrorPair] using
    hb t ht (n+u.length) _ (two_mul _).symm
      (Fin.append (chainLabels j n u.labels) (chainLabels j n u.labels)) _ i hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
