module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Insertion.Chain

/-! A fixed positive starting word may have a finer time gap than the insertion spacing. The smaller gap is preserved for every finite iterate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Insertion

open Filter MeasureTheory QFTInfra.Foundation Spatial
open Critical.Rotation (Positive Spaced Start prepend mirrorPair chainLabels)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS (insertionPointCenters)
open Half (Side Space gram axis)
open scoped ComplexConjugate Topology InnerProductSpace
variable {α : Type*} {f : Filter α} {v : α → ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {k l : ℕ}
    {i : Fin 3} {x : Config 2 k} {y : Config 2 l} {t : ℝ}

open Critical.Rotation (prepend_zero prepend_succ centers_zero centers_succ)

theorem head_le {r : ℝ} (hx : Spaced i r x) (ht : 0 < t) (hr : r ≤ t) : Spaced i r (prepend i t x) := by
  constructor
  · intro j
    refine Fin.cases ?_ (fun a => ?_) j
    · simp [Critical.Rotation.axis]; linarith
    · simp only [prepend_succ,Pi.add_apply,Pi.smul_apply,Critical.Rotation.axis,Pi.single_eq_same,
        smul_eq_mul,mul_one]
      linarith [hx.1 a]
  · intro a b
    refine Fin.cases ?_ (fun u => ?_) a
    · refine Fin.cases ?_ (fun v => ?_) b
      · simp
      · intro _
        simp only [prepend_zero,prepend_succ,Pi.add_apply,Pi.smul_apply,Critical.Rotation.axis,Pi.single_eq_same,
          smul_eq_mul,mul_one]
        rw [abs_sub_comm]
        exact le_trans (by linarith [hx.1 v]) (le_abs_self _)
    · refine Fin.cases ?_ (fun v => ?_) b
      · intro _
        simp only [prepend_zero,prepend_succ,Pi.add_apply,Pi.smul_apply,Critical.Rotation.axis,Pi.single_eq_same,
          smul_eq_mul,mul_one]
        exact le_trans (by linarith [hx.1 u]) (le_abs_self _)
      · intro huv
        simp only [prepend_succ,Pi.add_apply,add_sub_add_right_eq_sub]
        exact hx.2 _ _ (fun he => huv (congrArg Fin.succ he))

theorem spaced_chain {r : ℝ} (hx : Spaced i r x) (ht : 0 < t) (hr : r ≤ t) (n : ℕ) :
    Spaced i r (insertionPointCenters i t n x) := by
  induction n with
  | zero => exact hx.of_cast (Nat.zero_add k) (centers_zero _ _ _)
  | succ n ih => exact (head_le ih ht hr).of_cast (Nat.succ_add n k) (centers_succ _ _ _ _)

theorem spaced_small (hx : Positive i x) (ht : 0 < t) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ r ≤ t ∧ Spaced i r x := by
  have he : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ j, r < x j i :=
    eventually_all.mpr fun j => gt_mem_nhds (hx.1 j)
  have hg : ∀ᶠ r in 𝓝 (0:ℝ), ∀ a b, a ≠ b → r < |x a i - x b i| := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    by_cases hh : a = b
    · exact Eventually.of_forall fun _ h => (h hh).elim
    have hp : 0 < |x a i - x b i| := abs_pos.mpr (sub_ne_zero.mpr (hx.2.ne hh))
    exact (gt_mem_nhds hp).mono fun _ h _ => h
  have ha := hg.and (he.and ((eventually_lt_nhds zero_lt_one).and (eventually_lt_nhds ht)))
  obtain ⟨r,hr,hb,hc,hd,ht'⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
    (ha.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨r,hr,hd.le,ht'.le,fun j => le_trans (half_le_self hr.le) (hc j).le,?_⟩
  intro u w huw
  exact (hb u w huw).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Insertion
end
