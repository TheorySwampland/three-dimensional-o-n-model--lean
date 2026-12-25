module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current.Label
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyBoundary

/-! Labels of a boundary state move to an adjacent site at a bounded cost,
non-gaussianity/twoplane/current.md (2). The bond comparison passes from the
tori to the state, and the square left at the new site is removed by
integration by parts for the rotations of that single spin. This file has the
bond comparison and the derivatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current

open MeasureTheory Filter
open scoped Topology InnerProductSpace
open QuantumFieldTheory.SpinField.Critical (HasPositiveSpinMoments)
open QuantumFieldTheory.SpinField.Critical.Cut
  (generator speed speed_apply)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {a j : Fin N}
  {x y : Site} {w : List (Site × Fin N)}

/-- The mean of a list of coordinates. -/
def mean (ν : ProbabilityMeasure (SpinConfiguration N)) (w : List (Site × Fin N)) : ℝ :=
  ∫ σ, read w σ ∂ν.toMeasure

theorem continuous_read (w : List (Site × Fin N)) : Continuous (read w) := (Tame.read w).continuous

theorem integrable_read (ν : ProbabilityMeasure (SpinConfiguration N)) (w : List (Site × Fin N)) :
    Integrable (read w) ν.toMeasure :=
  (continuous_read w).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem mean_nonneg (hp : HasPositiveSpinMoments ν) (w : List (Site × Fin N)) : 0 ≤ mean ν w := by
  have h := hp w.length (fun m => (w.get m).2) (fun m => (w.get m).1)
  have he (σ : SpinConfiguration N) :
      ∏ m, (σ (w.get m).1).val (w.get m).2 = read w σ := by
    rw [read,← List.prod_ofFn]
    congr 1
    conv_rhs => rw [← List.ofFn_get w,List.map_ofFn]
    rfl
  simp only [QuantumFieldTheory.SpinField.Critical.spinMoment,he] at h
  exact h

theorem mean_torus {T : Type} [AddCommGroup T] [Fintype T] (hβ : 0 ≤ β) (p : Site →+ T)
    (e : LatticeBond) (a : Fin N) (w : List (Site × Fin N)) :
    β * mean (torusState N β p) ((e.1,a) :: (target e,a) :: w) ≤
      (1+β) * mean (torusState N β p) w := by
  have hr (w : List (Site × Fin N)) : mean (torusState N β p) w =
      (∫ η, read (w.map fun b => (p b.1,b.2)) η * torusWeight β p η ∂spinProduct N T) /
        torusPartition N β p := by
    rw [mean,torusState,integral_periodLaw p _ (continuous_read w),integral_torusLaw]
    simp only [read,List.map_map]
    rfl
  rw [hr,hr,← mul_div_assoc,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (torusPartition_pos N β p).le
  have h := torus_link hβ p (Tame.read (N := N) (w.map fun b => (p b.1,b.2))) (p e.1,e.2) a
  refine Eq.trans_le ?_ h
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  simp only [List.map_cons,read_cons,link,target,map_add,mul_assoc]

theorem mean_link (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν)
    (e : LatticeBond) (a : Fin N) (w : List (Site × Fin N)) :
    β * mean ν ((e.1,a) :: (target e,a) :: w) ≤ (1+β) * mean ν w := by
  have ht := (uniqueIsotropic_of_two_le hN h.pos).tendsto_torus (l := atTop)
    (p := dyadicProjection) (tendsto_const_nhds (x := β)) eventually_injOn_dyadic
  rw [h.unique _ (isotropicState_spec N β).1 (isotropicState_spec N β).2.1] at ht
  have hm (w : List (Site × Fin N)) :
      Tendsto (fun k => mean (torusState N β (dyadicProjection k)) w) atTop (𝓝 (mean ν w)) :=
    (ProbabilityMeasure.continuous_integral_continuousMap
      (⟨_,continuous_read w⟩ : C(SpinConfiguration N,ℝ))).continuousAt.tendsto.comp ht
  exact le_of_tendsto_of_tendsto' ((hm _).const_mul β) ((hm w).const_mul (1+β))
    fun k => mean_torus h.pos.le _ e a w

/-- The rotation of the spin at `y` in the plane of `a` and `j`. -/
abbrev turn (a j : Fin N) (y : Site) (t : ℝ) : SpinConfiguration N → SpinConfiguration N :=
  Infrared.flow (generator a j) (speed {y}) t

theorem generator_label (h : a ≠ j) (b : Fin N) (s : SpinSpace N) :
    (generator a j).op s b = if b = a then s j else if b = j then -s a else 0 := by
  by_cases hb : b = a
  · subst hb
    simp [generator,Infrared.planeGenerator_apply,EuclideanSpace.inner_single_left,h]
  · by_cases hc : b = j <;>
      simp [hb,hc,generator,Infrared.planeGenerator_apply,EuclideanSpace.inner_single_left,Ne.symm h]

theorem turn_label (h : a ≠ j) (y x : Site) (b : Fin N) (t : ℝ) (σ : SpinConfiguration N) :
    HasDerivAt (fun r => (turn a j y r σ x).val b)
      (if x = y then (if b = a then (turn a j y t σ x).val j else
        if b = j then -(turn a j y t σ x).val a else 0) else 0) t := by
  have hd := (EuclideanSpace.proj (𝕜 := ℝ) b).hasFDerivAt.comp_hasDerivAt t
    (Infrared.hasDerivAt_flow (generator a j) (speed {y}) t σ x)
  refine hd.congr_deriv ?_
  change speed {y} x * (generator a j).op (turn a j y t σ x).val b = _
  rw [generator_label h,speed_apply]
  simp only [Finset.mem_singleton,ite_mul,one_mul,zero_mul]

theorem turn_read (h : a ≠ j) (y : Site) (w : List (Site × Fin N)) :
    ∃ (D : SpinConfiguration N → ℝ) (q r : ℝ), Continuous D ∧ q ≤ w.length ∧ 0 ≤ r ∧
      (∀ t σ, HasDerivAt (fun s => read w (turn a j y s σ)) (D (turn a j y t σ)) t) ∧
      ∀ σ, (σ y).val a * (σ y).val j * D σ =
        (q * (σ y).val j ^ 2 - r * (σ y).val a ^ 2) * read w σ := by
  induction w with
  | nil =>
    exact ⟨fun _ => 0,0,0,continuous_const,by simp,le_rfl,
      fun t σ => by simpa using hasDerivAt_const t (1:ℝ),by simp⟩
  | cons b w ih =>
    obtain ⟨D,q,r,hD,hq,hr,hd,he⟩ := ih
    obtain ⟨x,b⟩ := b
    let E (σ : SpinConfiguration N) : ℝ := if x = y then (if b = a then (σ x).val j else
      if b = j then -(σ x).val a else 0) else 0
    have hE : Continuous E := by
      unfold E
      split_ifs
      exacts [continuous_label x j,(continuous_label x a).neg,continuous_const,continuous_const]
    refine ⟨fun σ => E σ * read w σ + (σ x).val b * D σ,
      q + (if x = y ∧ b = a then 1 else 0),r + (if x = y ∧ b = j then 1 else 0),
      (hE.mul (continuous_read w)).add ((continuous_label x b).mul hD),?_,?_,?_,?_⟩
    · push_cast [List.length_cons]
      split <;> linarith
    · split <;> linarith
    · intro t σ
      simp only [read_cons]
      exact (turn_label h y x b t σ).mul (hd t σ)
    · intro σ
      have hs := he σ
      rw [read_cons,show (σ y).val a * (σ y).val j * (E σ * read w σ + (σ x).val b * D σ) =
        (σ y).val a * (σ y).val j * E σ * read w σ +
          (σ x).val b * ((σ y).val a * (σ y).val j * D σ) by ring,hs]
      unfold E
      by_cases hx : x = y
      · subst hx
        by_cases hb : b = a
        · subst hb
          simp [h]
          ring
        · by_cases hc : b = j
          · subst hc
            simp [hb]
            ring
          · simp [hb,hc]
            ring
      · simp [hx]
        ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current
end
