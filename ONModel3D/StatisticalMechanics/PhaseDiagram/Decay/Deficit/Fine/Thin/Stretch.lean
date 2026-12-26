module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Thin.High

/-! Dilate a signed stencil by a factor of two. Its mass does not increase. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Thin

open Finset MeasureTheory Cumulant
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {p a : ℤ} {x z o : Site} {q t k l d n w R s : ℕ} {β ρ b B m : ℝ}
  {Z F : SpinConfiguration N → ℝ} {H : Site → Site → ℝ} {γ : Site → ℝ}

open Table.Smooth (box)

def push (s : ℕ) (γ : Site → ℝ) (v : Site → Site) (z : Site) : ℝ :=
  ∑ y ∈ box s, if v y = z then γ y else 0

def twice (z : Site) : Site := z+z

def Fits (s : ℕ) (v : Site → Site) : Prop := ∀ z ∈ box s, v z ∈ box (2*s)

theorem fits_twice (s : ℕ) : Fits s twice := by
  intro z hz
  refine Model.mem_box.mpr fun u => ?_
  have := abs_le.mp (Model.mem_box.mp hz u)
  simp only [twice,Pi.add_apply,abs_le]
  omega

theorem fits_id (s : ℕ) : Fits s id := by
  intro z hz
  exact Model.mem_box.mpr fun u => (Model.mem_box.mp hz u).trans (by omega)

variable {v : Site → Site}

theorem action_push (hv : Fits s v) (γ f : Site → ℝ) :
    action (2*s) (push s γ v) f = action s γ (fun z => f (v z)) := by
  simp only [action,push,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun z hz => by simp [hv z hz]

theorem push_mass (hv : Fits s v) (hc : Source.Cancels s l m γ) :
    ∑ z ∈ box (2*s), |push s γ v z| ≤ m := by
  refine (sum_le_sum fun z _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm]
  refine le_trans (le_of_eq ?_) hc.mass
  exact sum_congr rfl fun z hz => by simp [apply_ite abs,hv z hz]

def step (s l : ℕ) (γ : Site → ℝ) (z : Site) :=
  push s γ id z - ((2:ℝ)^l)⁻¹ * push s γ twice z

theorem action_step (f : Site → ℝ) :
    action (2*s) (step s l γ) f = action s γ f -
      ((2:ℝ)^l)⁻¹ * action (2*s) (push s γ twice) f := by
  conv_rhs => lhs; change action s γ (fun z => f (id z)); rw [← action_push (fits_id s)]
  simp only [action,step,sub_mul,sum_sub_distrib,mul_assoc,mul_sum]

theorem step_mass (hc : Source.Cancels s l m γ) :
    ∑ z ∈ box (2*s), |step s l γ z| ≤ 2*m := by
  have h₀ : ((2:ℝ)^l)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have h (z : Site) : |step s l γ z| ≤ |push s γ id z| + |push s γ twice z| := by
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul,abs_of_pos (by positivity : 0 < ((2:ℝ)^l)⁻¹)]
    exact mul_le_of_le_one_left (abs_nonneg _) h₀
  refine (sum_le_sum fun z _ => h z).trans ?_
  rw [sum_add_distrib,two_mul m]
  exact add_le_add (push_mass (fits_id _) hc) (push_mass (fits_twice _) hc)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Thin
end
