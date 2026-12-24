module

public import ONModel3D.StatisticalMechanics.Stiffness.Statement
public import Mathlib.Analysis.Fourier.AddCircleMulti

/-! A continuous function supported inside the unit cell is the sum of its
Fourier series over the cubic lattice, at every point of the closed cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Amplitude

open MeasureTheory UnitAddTorus Set

/-- The unit cell in which the phase of a lattice wave is `2π ∑ zᵢ tᵢ`. -/
def cell : Set Momentum := Icc (fun _ => -(1/2)) (fun _ => 1/2)

/-- The character of the lattice point `z` in units of full turns. -/
def turn (z : Site) (t : Momentum) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (∑ i, z i * t i : ℝ))

theorem continuous_turn (z : Site) : Continuous (turn z) := by
  unfold turn
  fun_prop

theorem norm_turn (z : Site) (t : Momentum) : ‖turn z t‖ = 1 := by
  rw [turn, show 2 * (Real.pi : ℂ) * Complex.I * (∑ i, z i * t i : ℝ) =
    ((2 * Real.pi * ∑ i, z i * t i : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

def toTorus (t : Momentum) : UnitAddTorus (Fin 3) := fun i => (t i : UnitAddCircle)

theorem mFourier_toTorus (z : Site) (t : Momentum) : mFourier z (toTorus t) = turn z t := by
  simp only [mFourier, ContinuousMap.coe_mk, toTorus, fourier_coe_apply, turn,
    Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  push_cast
  ring

theorem toTorus_eq {s t : Momentum} (hs : s ∈ cell) (ht : t ∈ cell) (h : toTorus s = toTorus t) :
    s = t ∨ (∃ i, 1/2 ≤ |s i|) ∧ ∃ i, 1/2 ≤ |t i| := by
  by_cases he : s = t
  · exact .inl he
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  have h0 : ((s i - t i : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, sub_eq_zero]
    exact congrFun h i
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff 1).mp h0
  rw [zsmul_eq_mul, mul_one] at hn
  have hs₁ : -(1/2) ≤ s i := hs.1 i
  have hs₂ : s i ≤ 1/2 := hs.2 i
  have ht₁ : -(1/2) ≤ t i := ht.1 i
  have ht₂ : t i ≤ 1/2 := ht.2 i
  have hz : n ≠ 0 := by
    rintro rfl
    exact hi (sub_eq_zero.mp (by simpa using hn.symm))
  have h1 : (1 : ℝ) ≤ |s i - t i| := by
    rw [← hn, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hz
  refine .inr ⟨⟨i, ?_⟩, ⟨i, ?_⟩⟩ <;> rcases le_abs.mp h1 with h1 | h1 <;>
    first | exact le_abs.mpr (.inl (by linarith)) | exact le_abs.mpr (.inr (by linarith))

variable {φ : Momentum → ℂ}

theorem exists_lift (hc : Continuous φ) (hs : ∀ t, (∃ i, 1/2 ≤ |t i|) → φ t = 0) :
    ∃ g : C(UnitAddTorus (Fin 3), ℂ), ∀ t ∈ cell, g (toTorus t) = φ t := by
  have hq : Topology.IsQuotientMap (fun t : cell => toTorus t.val) := by
    have hcont : Continuous (fun t : cell => toTorus t.val) := by
      refine continuous_pi fun i => ?_
      exact (AddCircle.continuous_mk' 1).comp ((continuous_apply i).comp continuous_subtypeVal)
    have : CompactSpace cell := isCompact_iff_compactSpace.mp isCompact_Icc
    refine hcont.isClosedMap.isQuotientMap hcont fun x => ?_
    let y := measurableEquivPiIoc (fun _ : Fin 3 => (-(1/2) : ℝ)) x
    refine ⟨⟨y.val,?_⟩,(measurableEquivPiIoc (fun _ : Fin 3 => (-(1/2) : ℝ))).symm_apply_apply x⟩
    exact ⟨fun i => (y.property i).1.le,fun i => (y.property i).2.trans (by norm_num)⟩
  let f : C(cell, ℂ) := ⟨fun t => φ t.val, hc.comp continuous_subtypeVal⟩
  let p : C(cell, UnitAddTorus (Fin 3)) := ⟨fun t => toTorus t.val, hq.continuous⟩
  have hf : Function.FactorsThrough f p := by
    intro s t h
    rcases toTorus_eq s.property t.property h with h | ⟨h₁,h₂⟩
    · exact congrArg φ h
    · exact (hs _ h₁).trans (hs _ h₂).symm
  refine ⟨Topology.IsQuotientMap.lift (f := p) hq f hf, fun t ht => ?_⟩
  exact DFunLike.congr_fun (Topology.IsQuotientMap.lift_comp (f := p) hq f hf) (⟨t,ht⟩ : cell)

/-- The Fourier coefficient with the sign that synthesizes `φ`. -/
def coefficient (φ : Momentum → ℂ) (z : Site) : ℂ := ∫ t, turn (-z) t * φ t

theorem hasSum_turn (hc : Continuous φ) (hs : ∀ t, (∃ i, 1/2 ≤ |t i|) → φ t = 0)
    (h : Summable (coefficient φ)) {t : Momentum} (ht : t ∈ cell) :
    HasSum (fun z => coefficient φ z * turn z t) (φ t) := by
  obtain ⟨g,hg⟩ := exists_lift hc hs
  have he : mFourierCoeff g = coefficient φ := by
    funext z
    rw [mFourierCoeff_eq_integral g z (fun _ => -(1/2))]
    refine Eq.trans (b := ∫ s in {x : Momentum | ∀ i, x i ∈ Ioc (-(1/2) : ℝ) (-(1/2) + 1)},
      turn (-z) s * φ s) ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero ?_)
    · refine setIntegral_congr_fun ?_ fun s hs => ?_
      · exact MeasurableSet.univ_pi' fun _ => measurableSet_Ioc
      · have hm : s ∈ cell := ⟨fun i => (hs i).1.le, fun i => (hs i).2.trans (by norm_num)⟩
        change mFourier (-z) (toTorus s) • g (toTorus s) = _
        rw [mFourier_toTorus, hg s hm, smul_eq_mul]
    · intro s hn
      rw [hs s, mul_zero]
      simp only [mem_ofPred_eq, not_forall, mem_Ioc, not_and_or, not_lt, not_le] at hn
      obtain ⟨i,hi | hi⟩ := hn
      · exact ⟨i, le_abs.mpr (.inr (by linarith))⟩
      · exact ⟨i, le_abs.mpr (.inl (by linarith))⟩
  have hsum := hasSum_mFourier_series_apply_of_summable (f := g) (he ▸ h) (toTorus t)
  simpa only [he, smul_eq_mul, mFourier_toTorus, hg t ht] using hsum

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Amplitude
end
