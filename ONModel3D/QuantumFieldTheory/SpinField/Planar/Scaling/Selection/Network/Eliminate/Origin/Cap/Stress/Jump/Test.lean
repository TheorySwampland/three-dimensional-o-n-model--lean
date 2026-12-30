module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Jump.Box
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Extend a plane test to a compact spacetime test. Its time cutoff avoids
all nonzero mark times, including those closest to the plane. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Jump

open Set MeasureTheory Filter QFTInfra.Foundation
open scoped Topology ContDiff

variable {n : ℕ} {y : Config 2 n} {f : ℂ → ℝ} {c : Fin n → ℝ}

private theorem time_gap (y : Config 2 n) :
    ∃ r > (0:ℝ), ∀ i, y i 0 ≠ 0 → r < dist (y i 0) 0 := by
  have h (i : Fin n) : ∀ᶠ r in 𝓝[>] (0 : ℝ), y i 0 ≠ 0 → r < dist (y i 0) 0 := by
    by_cases hi : y i 0 = 0
    · exact .of_forall fun _ hn => (hn hi).elim
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (dist_pos.mpr hi))] with r hr
    exact fun _ => hr
  have hh : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  exact (hh.and (eventually_all.mpr h)).exists

theorem continuous_slice (t : ℝ) : Continuous (fun z : ℂ => (![t,z.re,z.im] : Point 2)) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_const
  · exact Complex.continuous_re
  · exact Complex.continuous_im

theorem test_cylinder_gap {Y : Set (Config 2 n)} {r : ℝ} (hr : 0 < r)
    (hgap : ∀ y ∈ Y, ∀ i, y i 0 ≠ 0 → r < dist (y i 0) 0)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (he : ∀ y ∈ Y, ∀ i, (y i 0 = 0 ∧ f =ᶠ[𝓝 ⟨y i 1,y i 2⟩] fun _ => c i) ∨
      (y i 0 ≠ 0 ∧ c i = 0)) :
    ∃ g : Point 2 → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∀ y ∈ Y, ∀ i, g =ᶠ[𝓝 (y i)] fun _ => c i) ∧
      ∀ᶠ t in 𝓝 0, ∀ z : ℂ, g ![t,z.re,z.im] = f z := by
  let b : ContDiffBump (0 : ℝ) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let p : Point 2 → ℂ := fun x => ⟨x 1,x 2⟩
  have hp : ContDiff ℝ ∞ p :=
    Complex.equivRealProdCLM.symm.contDiff.comp
      ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1).prodMk (contDiff_apply ℝ _ 2))
  let g (x : Point 2) := b (x 0) * f (p x)
  refine ⟨g,(b.contDiff.comp (contDiff_apply ℝ _ 0)).mul (hf.comp hp),?_,?_,?_⟩
  · let E (v : ℝ × ℂ) : Point 2 := ![v.1,v.2.re,v.2.im]
    have hE : Continuous E := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_fst
      · exact Complex.continuous_re.comp continuous_snd
      · exact Complex.continuous_im.comp continuous_snd
    refine HasCompactSupport.of_support_subset_isCompact ((IsCompact.prod b.hasCompactSupport hc).image hE)
      fun x hx => ⟨(x 0,p x),⟨subset_tsupport _ ?_,subset_tsupport _ ?_⟩,?_⟩
    · exact left_ne_zero_of_mul hx
    · exact right_ne_zero_of_mul hx
    · funext i
      fin_cases i <;> rfl
  · intro y hy i
    have hb' : y i 0 ≠ 0 → ⇑b =ᶠ[𝓝 (y i 0)] 0 := by
      intro hi
      filter_upwards [((continuous_id.dist continuous_const).tendsto (y i 0)).eventually_const_lt
        (hgap y hy i hi)] with t ht
      exact b.zero_of_le_dist ht.le
    have ht := (show Continuous fun x : Point 2 => x 0 from continuous_apply 0).tendsto (y i)
    rcases he y hy i with ⟨hi,h⟩ | ⟨hi,h⟩
    · rw [hi] at ht
      filter_upwards [ht.eventually b.eventuallyEq_one,(hp.continuous.tendsto (y i)).eventually h]
        with x h₁ h₂
      change b (x 0) = 1 at h₁
      exact (congrArg₂ (· * ·) h₁ h₂).trans (one_mul _)
    filter_upwards [ht.eventually (hb' hi)] with x hx
    exact (mul_eq_zero_of_left hx _).trans h.symm
  · filter_upwards [b.eventuallyEq_one] with t ht z
    exact congrArg (· * f z) ht |>.trans (one_mul _)

theorem test_cylinder_on {Y : Set (Config 2 n)} (hY : Y.Nonempty)
    (ht : ∀ y ∈ Y, ∀ y' ∈ Y, ∀ i, y i 0 = y' i 0)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (he : ∀ y ∈ Y, ∀ i, (y i 0 = 0 ∧ f =ᶠ[𝓝 ⟨y i 1,y i 2⟩] fun _ => c i) ∨
      (y i 0 ≠ 0 ∧ c i = 0)) :
    ∃ g : Point 2 → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∀ y ∈ Y, ∀ i, g =ᶠ[𝓝 (y i)] fun _ => c i) ∧
      ∀ᶠ t in 𝓝 0, ∀ z : ℂ, g ![t,z.re,z.im] = f z := by
  obtain ⟨y₀,hy₀⟩ := hY
  obtain ⟨r,hr,hgap⟩ := time_gap y₀
  refine test_cylinder_gap hr ?_ hf hc he
  intro y hy i
  rw [ht y hy y₀ hy₀ i]
  exact hgap i

theorem test_cylinder (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (he : ∀ i, (y i 0 = 0 ∧ f =ᶠ[𝓝 ⟨y i 1,y i 2⟩] fun _ => c i) ∨
      (y i 0 ≠ 0 ∧ c i = 0)) :
    ∃ g : Point 2 → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∀ i, g =ᶠ[𝓝 (y i)] fun _ => c i) ∧
      ∀ᶠ t in 𝓝 0, ∀ z : ℂ, g ![t,z.re,z.im] = f z := by
  obtain ⟨g,hs,hb,heq,ht⟩ := test_cylinder_on (singleton_nonempty y) (by simp)
    hf hc (c := c) (by simpa only [Set.mem_singleton_iff,forall_eq] using he)
  exact ⟨g,hs,hb,heq y rfl,ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Jump
end
