module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Limit.Mass
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Compare.Source
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Window.Reading
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Score.Definition

/-! A common finite reference for all exteriors. Both the exponential
test and its free expectation lie between zero and the same bound
depending only on the fixed source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Limit

open Filter ExternalField
open LeeYang (mean prior)
open ShortArm.Flag (Bond)
open Cut (mass contacts outer)

variable {N : ℕ+} {β h : ℝ} {a j : Fin N} {S Λ : Finset Site} {b w : Profile N}
    {B D : Finset Bond} {F : Pattern N Λ → ℝ} {c C ε t : ℝ} {r R : ℕ}
open PhaseDiagram.Decay.Radial (rad mem_box_iff)
open LayerBridge.Capacity (mean_const mean_mono mean_le)

def reference (β : ℝ) (j : Fin N) (h : ℝ) (b : Profile N) (r : ℕ) :=
  mean (action β (box r) (axial j h) 0) (fun σ => Real.exp (source (box r) b 0 σ))

theorem exponential (hs : ∀ x ∉ S, b x = 0) (σ : Pattern N Λ) :
    Real.exp (source Λ b 0 σ) ∈ Set.Icc 0 (Real.exp (Compare.weight S b)) :=
  ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr (le_of_abs_le (Compare.source_bound hs σ))⟩

theorem reference_mem (β : ℝ) (j : Fin N) (h : ℝ) (r : ℕ)
    (hs : ∀ x ∉ S, b x = 0) :
    reference β j h b r ∈ Set.Icc 0 (Real.exp (Compare.weight S b)) := by
  have hc := Mixed.continuous_action β (box r) (axial j h) 0
  have hf := (Mixed.continuous_source (box r) b 0).rexp
  exact ⟨(mean_const hc 0).symm.trans_le
    (mean_mono hc continuous_const hf fun σ => (exponential hs σ).1),
    mean_le hc hf fun σ => (exponential hs σ).2⟩

theorem interior (β : ℝ) (j : Fin N) (h : ℝ) (R : ℕ) (τ : SpinConfiguration N)
    (x : Site) (hx : rad x < R) : Window.profile β j h (box R) τ x = axial j h x :=
  Window.profile_inner β j h R τ x (mem_box_iff.mpr hx.le) hx

theorem radii (S : Finset Site) :
    ∀ᶠ n : ℕ in atTop, 2*n < n^8 ∧ S ⊆ box (n^8) := by
  filter_upwards [eventually_ge_atTop 3,eventually_ge_atTop (S.sup rad)] with n hn hS
  have h : 2*n < n^8 := by
    have h₁ : 2*n < n^2 := by
      rw [sq]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    exact h₁.trans_le (Nat.pow_le_pow_right (by omega) (by decide))
  refine ⟨h,fun x hx => mem_box_iff.mpr ?_⟩
  exact (Finset.le_sup (f := rad) hx).trans (hS.trans (by omega))

theorem read_bound (hβ : 0 ≤ β) (hs : ∀ x ∉ S, b x = 0) (hS : S ⊆ box R)
    (τ : SpinConfiguration N) (hε : 0 ≤ ε)
    (hg : ∀ D ⊆ outer (box R) (box r), contacts R r D = 0 →
      let w := Window.profile β j h (box R) τ
      let B := outer (box R) (box r)
      let m := mass β a (box R) w B D (fun _ => 1)
      |mass β a (box R) w B D (fun σ => Real.exp (source (box R) b 0 σ)) -
        reference β j h b r * m| ≤ ε * m)
    (ht : let w := Window.profile β j h (box R) τ
          let B := outer (box R) (box r)
          ∑ D ∈ B.powerset, (contacts R r D : ℝ) * mass β a (box R) w B D (fun _ => 1) ≤
            t * LeeYang.partition (action β (box R) w 0)) :
    |Window.read β j h S b R τ - reference β j h b r| ≤
      ε + Real.exp (Compare.weight S b)*t := by
  rw [Window.read_mean β j h hS hs]
  exact mixture hβ (Mixed.continuous_source _ _ _).rexp (exponential hs)
    (reference_mem _ _ _ _ hs) hε (contacts R r) hg ht

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Limit
end
