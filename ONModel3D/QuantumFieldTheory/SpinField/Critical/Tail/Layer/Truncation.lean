module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer.Feature

/-! Positivity and logarithmic comparison under uniform approximation
of a compact two-layer kernel. The truncation threshold is independent
of the torus size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer

open Filter MeasureTheory StatisticalMechanics
open scoped Topology InnerProductSpace

variable {X : Type} [TopologicalSpace X] [CompactSpace X] {ε : ℝ}

abbrev Kernel (X : Type) [TopologicalSpace X] := C(X,C(X,ℝ))

def Positive (K : Kernel X) : Prop := ∀ x y, 0 < K x y

def wedge (f g : C(X,ℝ)) : Kernel X :=
  ⟨fun x => f x • g - g x • f,
    (f.continuous.smul continuous_const).sub (g.continuous.smul continuous_const)⟩

def perturb (K : Kernel X) (f g : C(X,ℝ)) (t : ℝ) := K + t • wedge f g

theorem perturb_apply (K : Kernel X) (f g : C(X,ℝ)) (t : ℝ) (x y : X) :
    perturb K f g t x y = K x y + t * (f x * g y - g x * f y) := rfl

theorem positive_open : IsOpen {K : Kernel X | Positive K} := by
  have h := ContinuousMap.isOpen_setOfPred_range_subset (X := X)
    (ContinuousMap.isOpen_setOfPred_range_subset (X := X) (isOpen_Ioi (a := (0:ℝ))))
  simpa only [Set.range_subset_iff,Set.mem_ofPred_eq,Set.mem_Ioi,Positive] using h

variable {K : Kernel X} {A : ℕ → Kernel X}

theorem Positive.perturb (hK : Positive K) (f g : C(X,ℝ)) :
    ∀ᶠ t in 𝓝 (0:ℝ), Positive (Layer.perturb K f g t) := by
  have hc : Continuous (Layer.perturb K f g) := continuous_const.add
    (continuous_id.smul continuous_const)
  exact hc.continuousAt.eventually (positive_open.eventually_mem
    (show Layer.perturb K f g 0 ∈ _ by simpa only [Layer.perturb,zero_smul,add_zero,
      Set.mem_ofPred_eq] using hK))

theorem Positive.compare (hK : Positive K) (hA : Tendsto A atTop (𝓝 K)) (hε : 0 < ε) :
    ∀ᶠ n in atTop, Positive (A n) ∧
      (∀ x y, K x y ≤ Real.exp ε * A n x y) ∧ (∀ x y, A n x y ≤ Real.exp ε * K x y) := by
  have hp : Positive (Real.exp ε • K - K) := by
    intro x y
    exact sub_pos.mpr (lt_mul_of_one_lt_left (hK x y) (Real.one_lt_exp_iff.mpr hε))
  have ha := (hA.const_smul (Real.exp ε)).sub (tendsto_const_nhds (x := K))
  have hb := (tendsto_const_nhds (x := Real.exp ε • K)).sub hA
  filter_upwards [hA.eventually (positive_open.eventually_mem hK),
    ha.eventually (positive_open.eventually_mem hp),hb.eventually (positive_open.eventually_mem hp)]
    with n hn h₁ h₂
  exact ⟨hn,fun x y => (sub_pos.mp (h₁ x y)).le,fun x y => (sub_pos.mp (h₂ x y)).le⟩

theorem perturb_tendsto (hA : Tendsto A atTop (𝓝 K)) (f g : C(X,ℝ)) (t : ℝ) :
    Tendsto (fun n => perturb (A n) f g t) atTop (𝓝 (perturb K f g t)) :=
  hA.add tendsto_const_nhds

omit [CompactSpace X] in
theorem wedge_swap (f g : C(X,ℝ)) (x y : X) : wedge g f x y = -wedge f g x y :=
  (neg_sub _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer
end
