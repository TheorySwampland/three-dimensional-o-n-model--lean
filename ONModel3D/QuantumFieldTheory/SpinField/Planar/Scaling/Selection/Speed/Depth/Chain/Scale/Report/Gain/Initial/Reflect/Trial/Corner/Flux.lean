module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Corner.Translate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Shift
import Mathlib.Tactic.Ring

/-! The sum of the spin subtractions is fixed by the exterior.
A unit translation in the sum exposes only boundary values, where
the two sets of spins agree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open Carrier.Feedback (shift_sum shift_boundary)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {u n L : ℕ} {σ τ : Ω}

private theorem gen_outer (j : Fin 3) {i : Site} (hi : i ∉ box (u+6))
    (hs : ∀ w, index 0 L w ∉ box u → σ w = τ w) :
    gen L j (StatisticalMechanics.shift (Block.center 0 L i) σ) =
      gen L j (StatisticalMechanics.shift (Block.center 0 L i) τ) := by
  have hc := supported_centered (A := Unit) (gen_supported L j)
  exact hc.spins (fun _ => ()) (shifted_spins i (fun w hw => hs w (window_away hi le_rfl hw)))

private theorem gen_shift (j : Fin 3) (i : Site) (σ : Ω) :
    StatisticalMechanics.shift (jump (2*L+1) j) (StatisticalMechanics.shift (Block.center 0 L i) σ) =
      StatisticalMechanics.shift (Block.center 0 L (i + Pi.single j 1)) σ := by
  have hc : Block.center 0 L (Pi.single j 1) = jump (2*L+1) j := by
    funext k
    by_cases hk : k = j
    · subst k
      simp [Block.center,Block.width,jump]
    simp [Block.center,Block.width,jump,hk]
  funext w
  simp only [StatisticalMechanics.shift,← hc,← add_assoc,center_add]

private theorem gen_sum (j : Fin 3) (hu : u+7 ≤ n)
    (hs : ∀ w, index 0 L w ∉ box u → σ w = τ w) :
    let G (η : Ω) (i : Site) := gen L j (StatisticalMechanics.shift (Block.center 0 L i) η)
    (∑ i ∈ box n, (G σ (i + Pi.single j 1) - G σ i)) =
      ∑ i ∈ box n, (G τ (i + Pi.single j 1) - G τ i) := by
  intro G
  let v : Site := Pi.single j 1
  let H (i) := G σ i - G τ i
  have hm : v ∈ box 1 := (box_mem_iff _ _).mpr fun k => by
    by_cases hk : k = j
    · subst k; simp [v]
    simp [v,hk]
  have hv : ‖v‖ ≤ 1 := by simpa using Critical.mem_box_norm.mp hm
  have hz (i : Site) (hi : (n:ℝ) < ‖i‖ + 1) : |H i| ≤ 0 := by
    have hi' : i ∉ box (u+6) := fun h => hi.not_ge
      ((add_le_add (Critical.mem_box_norm.mp h) le_rfl).trans (by
        exact_mod_cast (show u+6+1 ≤ n by omega)))
    exact abs_nonpos_iff.mpr (sub_eq_zero.mpr (gen_outer j hi' hs))
  have h₀ := shift_sum (box n) v H
    (fun i hi hi' => hz i (shift_boundary hv (.inl ⟨hi,hi'⟩)).1)
    (fun i hi hi' => hz i (shift_boundary hv (.inr ⟨hi,hi'⟩)).1) le_rfl
  rw [mul_zero] at h₀
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  refine Eq.trans ?_ (abs_nonpos_iff.mp h₀)
  exact sum_congr rfl fun i _ => by unfold H v; ring

theorem level_sum (ν : ProbabilityMeasure Ω) (hu : u+7 ≤ n)
    (hs : ∀ w, index 0 L w ∉ box u → σ w = τ w) :
    (∑ i ∈ box n, level ν L (gen L) (StatisticalMechanics.shift (Block.center 0 L i) σ)) =
      ∑ i ∈ box n, level ν L (gen L) (StatisticalMechanics.shift (Block.center 0 L i) τ) := by
  simp only [level,flux,gen_shift,sum_add_distrib]
  refine congrArg (· + ∑ _i ∈ box n, ∫ η, reading L η ∂ν.toMeasure) ?_
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun j _ => gen_sum j hu hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
