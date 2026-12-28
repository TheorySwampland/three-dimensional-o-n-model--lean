module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Harmonic.Analytic

/-! Independent periods for the individual coordinates suffice
to bound the derivatives of every order. No commensurability
between the tags and the other inputs is needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Harmonic

open UniqueCFT.Report (Law)
open Real

private theorem wrap {w : ℝ} (hw : 0 < w) (x : ℝ) :
    ∃ a, x+a ∈ Set.Icc (0:ℝ) (2*π/w) ∧ ∀ y : ℝ, sin (w * (y+a)) = sin (w*y) := by
  let T := 2*π/w
  let k := ⌊x/T⌋
  have ht : 0 < T := by unfold T; positivity
  refine ⟨-((k:ℝ)*T),⟨?_,?_⟩,fun y => ?_⟩
  · rw [← sub_eq_add_neg]
    exact sub_nonneg.mpr ((le_div_iff₀ ht).mp (Int.floor_le _))
  · have hu := (div_lt_iff₀ ht).mp (Int.lt_floor_add_one (x/T))
    change x + -((⌊x/T⌋:ℝ)*T) ≤ T
    linarith only [hu]
  rw [show w * (y + -((k:ℝ)*T)) = w * y + ((-k:ℤ):ℝ) * (2*π) by
    unfold T
    rw [Int.cast_neg]
    field_simp,Real.sin_add_int_mul_two_pi]

variable {I A : Type} [Fintype I] [Fintype A] {w : I → ℝ}

theorem Through.bounded {f : (I → ℝ) → ℝ} (h : Through w f)
    (hw : ∀ i, 0 < w i) (hf : ∀ x, AnalyticAt ℝ f x) (k : ℕ) :
    ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ B := by
  have ha : AnalyticOnNhd ℝ f Set.univ := fun x _ => hf x
  have hc : Continuous (iteratedFDeriv ℝ k f) :=
    (show ContDiff ℝ k f from ha.contDiff).continuous_iteratedFDeriv'
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:I → ℝ)) (b := fun i => 2*π / w i)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨B,fun x => ?_⟩
  choose a ha' hh using fun i => wrap (hw i) (x i)
  have he : (fun y => f (y+a)) = f := funext fun y => h (y+a) y (fun i => hh i (y i))
  have hb := hB (x+a) ⟨fun i => (ha' i).1,fun i => (ha' i).2⟩
  rwa [← iteratedFDeriv_comp_add_right,he] at hb

theorem Through.bounds {T : (I → ℝ) → Law A} (h : Through w T)
    (hw : ∀ i, 0 < w i) (ha : ∀ a x, AnalyticAt ℝ (fun z => (T z).mass a) x) (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ a x, ‖iteratedFDeriv ℝ k (fun z => (T z).mass a) x‖ ≤ B := by
  have hh (a : A) : Through w (fun z => (T z).mass a) :=
    fun x y he => congrArg (fun p : Law A => p.mass a) (h x y he)
  choose C hC using fun a => (hh a).bounded hw (ha a) k
  refine ⟨1 + ∑ a, |C a|,by positivity,fun a x => (hC a x).trans ?_⟩
  exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun b => |C b|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ a)).trans (le_add_of_nonneg_left zero_le_one))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Harmonic
