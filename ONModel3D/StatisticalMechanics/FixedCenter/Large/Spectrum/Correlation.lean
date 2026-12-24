module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Bond
import Mathlib.Tactic.Linarith

/-! Correlations of the time components of the current of one internal
plane. A time reflection changes the sign of the current, a transverse
reflection does not, continuity/pressure-reverse.md, lines 47–60. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum

open MeasureTheory PhaseDiagram
open QuantumFieldTheory.SpinField.Critical (PreservesBonds integral_torusLaw_affine)

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] {p : Site →+ T} {β : ℝ} {i j : Fin N}

theorem wedge_comm (i j : Fin N) (s t : Spin N) : wedge i j s t = -wedge i j t s := by
  unfold wedge
  ring

theorem continuous_wedge (i j : Fin N) :
    Continuous fun z : Spin N × Spin N => wedge i j z.1 z.2 := by
  have h (k : Fin N) : Continuous fun s : Spin N => s.val k :=
    (EuclideanSpace.proj k).continuous.comp continuous_subtypeVal
  exact (((h i).comp continuous_fst).mul ((h j).comp continuous_snd)).sub
    (((h j).comp continuous_fst).mul ((h i).comp continuous_snd))

/-- The current through the time bond which starts at `x`. -/
def current (p : Site →+ T) (i j : Fin N) (x : T) (η : T → Spin N) : ℝ :=
  wedge i j (η x) (η (x + step p 0))

omit [Fintype T] in
theorem continuous_current (p : Site →+ T) (i j : Fin N) (x : T) :
    Continuous (current p i j x) :=
  (continuous_wedge i j).comp (g := fun z : Spin N × Spin N => wedge i j z.1 z.2)
    (f := fun η : T → Spin N => (η x,η (x + step p 0)))
    ((continuous_apply x).prodMk (continuous_apply (x + step p 0)))

def corr (β : ℝ) (p : Site →+ T) (i j : Fin N) (y : T) : ℝ :=
  ∫ η, current p i j 0 η * current p i j y η ∂(torusLaw N β p).toMeasure

theorem integral_current (x y : T) :
    (∫ η, current p i j x η * current p i j y η ∂(torusLaw N β p).toMeasure) =
      corr β p i j (y - x) := by
  have h := (stationary_torusLaw N β p).integral_shift x
    ((continuous_current p i j 0).mul (continuous_current p i j (y-x)))
  refine Eq.trans ?_ h
  refine integral_congr_ae (.of_forall fun η => ?_)
  simp only [Pi.mul_apply,current,torusShift,add_zero,zero_add,← add_assoc,
    add_sub_cancel]

theorem corr_neg (y : T) : corr β p i j (-y) = corr β p i j y := by
  rw [← zero_sub,← integral_current,corr]
  exact integral_congr_ae (.of_forall fun η => mul_comm _ _)

theorem corr_map {e : T ≃+ T} {π : Equiv.Perm (Fin 3)} (he : PreservesBonds p e π)
    (h : e (step p 0) = step p 0 ∨ e (step p 0) = -step p 0) (y : T) :
    corr β p i j (e y) = corr β p i j y := by
  have hi := integral_torusLaw_affine p e π he 0 β
    (fun η => current p i j 0 η * current p i j y η)
  refine Eq.trans ?_ hi
  rcases h with h | h
  · refine integral_congr_ae (.of_forall fun η => ?_)
    simp only [current,zero_add,map_zero,map_add,h]
  · have hc := integral_current (β := β) (p := p) (i := i) (j := j) (-step p 0) (e y - step p 0)
    rw [show e y - step p 0 - -step p 0 = e y by abel] at hc
    refine hc.symm.trans (integral_congr_ae (.of_forall fun η => ?_))
    simp only [current,zero_add,map_zero,map_add,h,neg_add_cancel,sub_add_cancel]
    rw [wedge_comm i j (η 0),wedge_comm i j (η (e y)),neg_mul_neg,sub_eq_add_neg]

namespace Mirror

variable {d : Fin 3} (R : Mirror p d)

/-- The sites whose current is read on the chosen side. -/
def Reads (x : T) : Prop := x ∈ R.half ∧ x + step p 0 ∈ R.half

theorem quadratic (hβ : 0 ≤ β) {θ : T → T} {s : ℝ}
    (hc : ∀ x (η : T → Spin N), current p i j x (η ∘ R.map) = s * current p i j (θ x) η)
    {w : T → ℝ} (hw : ∀ x, w x ≠ 0 → R.Reads x) :
    0 ≤ s * ∑ x, ∑ y, w x * w y * corr β p i j (θ y - x) := by
  let G (η : T → Spin N) := ∑ x, w x * current p i j x η
  have hg : Continuous G :=
    continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_current p i j x)
  have hd : DependsOn G R.half := by
    intro η ζ h
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : w x = 0
    · rw [hx,zero_mul,zero_mul]
    · obtain ⟨h1,h2⟩ := hw x hx
      rw [current,current,h _ h1,h _ h2]
  refine (R.integral_nonneg hβ hg hd).trans_eq ?_
  have he (η : T → Spin N) : G η * G (η ∘ R.map) =
      ∑ x, ∑ y, (s * (w x * w y)) * (current p i j x η * current p i j (θ y) η) := by
    simp only [G,hc]
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hi (x y : T) : Integrable (fun η : T → Spin N =>
      (s * (w x * w y)) * (current p i j x η * current p i j (θ y) η))
      (torusLaw N β p).toMeasure :=
    (continuous_const.mul ((continuous_current p i j x).mul
      (continuous_current p i j (θ y)))).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [he]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => hi x y,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_const_mul,integral_current]
  ring

omit [Fintype T] in
theorem current_normal (R : Mirror p 0) (x : T) (η : T → Spin N) :
    current p i j x (η ∘ R.map) = -1 * current p i j (R.map x - step p 0) η := by
  simp only [current,Function.comp_apply,R.normal,sub_add_cancel]
  rw [wedge_comm,neg_one_mul]

omit [Fintype T] in
theorem current_lateral (hd : 0 ≠ d) (x : T) (η : T → Spin N) :
    current p i j x (η ∘ R.map) = 1 * current p i j (R.map x) η := by
  simp only [current,Function.comp_apply,R.lateral _ _ hd,one_mul]

end Mirror

section Prism

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- The three reflections and the exchange of transverse axes. -/
def flip : (ZMod n × ZMod M × ZMod M) ≃+ (ZMod n × ZMod M × ZMod M) where
  toFun x := (-x.1,x.2)
  invFun x := (-x.1,x.2)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by simp [add_comm]

def fold : (ZMod n × ZMod M × ZMod M) ≃+ (ZMod n × ZMod M × ZMod M) where
  toFun x := (x.1,-x.2.1,x.2.2)
  invFun x := (x.1,-x.2.1,x.2.2)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by simp [add_comm]

def swap : (ZMod n × ZMod M × ZMod M) ≃+ (ZMod n × ZMod M × ZMod M) where
  toFun x := (x.1,x.2.2,x.2.1)
  invFun x := (x.1,x.2.2,x.2.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem corr_time (t : ZMod n) (y : ZMod M × ZMod M) :
    corr β (prismMap n M) i j (-t,y) = corr β (prismMap n M) i j (t,y) := by
  refine corr_map (e := flip) (π := Equiv.refl _) (fun k => ?_) (Or.inr ?_) (t,y)
  · change flip (step (prismMap n M) k) = step (prismMap n M) k ∨
      flip (step (prismMap n M) k) = -step (prismMap n M) k
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    · right; rw [step_zero]; ext <;> simp [flip]
    · left; rw [step_one]; ext <;> simp [flip]
    · left; rw [step_two]; ext <;> simp [flip]
  · rw [step_zero]; ext <;> simp [flip]

theorem corr_side (t : ZMod n) (x z : ZMod M) :
    corr β (prismMap n M) i j (t,-x,z) = corr β (prismMap n M) i j (t,x,z) := by
  refine corr_map (e := fold) (π := Equiv.refl _) (fun k => ?_) (Or.inl ?_) (t,x,z)
  · change fold (step (prismMap n M) k) = step (prismMap n M) k ∨
      fold (step (prismMap n M) k) = -step (prismMap n M) k
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    · left; rw [step_zero]; ext <;> simp [fold]
    · right; rw [step_one]; ext <;> simp [fold]
    · left; rw [step_two]; ext <;> simp [fold]
  · rw [step_zero]; ext <;> simp [fold]

theorem corr_swap (t : ZMod n) (x z : ZMod M) :
    corr β (prismMap n M) i j (t,z,x) = corr β (prismMap n M) i j (t,x,z) := by
  refine corr_map (e := swap) (π := Equiv.swap 1 2) (fun k => Or.inl ?_) (Or.inl ?_) (t,x,z)
  · change swap (step (prismMap n M) k) = step (prismMap n M) (Equiv.swap 1 2 k)
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    · rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),step_zero]
      rfl
    · rw [Equiv.swap_apply_left,step_one,step_two]
      rfl
    · rw [Equiv.swap_apply_right,step_one,step_two]
      rfl
  · rw [step_zero]
    rfl

end Prism

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum
end
