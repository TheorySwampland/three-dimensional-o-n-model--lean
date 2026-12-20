module

public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Projection
public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Cell
public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Covariance

/-! Translating a window of squared amplitudes and its sign kernels,
os/vector/patch.md, lines 32–35. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

open MeasureTheory PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Sign (Assignment)
open Replacement (moveSigns signAt)
open Amplitude (profile value w energy mass prob prior)
open AxialComparison (amplitudePrior otherBlock)
open scoped unitInterval

theorem signAt_move (a : Site) (D : Finset Site) (b : Assignment D) (x : Site) :
    signAt (moveSigns a D b) (a + x) = signAt b x := by
  by_cases hx : x ∈ D
  · have he : moveSigns a D b (moveIndex a D ⟨x, hx⟩) = b ⟨x, hx⟩ := by
      simp [moveSigns]
    rw [signAt, dite_eq_left ((mem_move a x).mpr hx), signAt, dite_eq_left hx]
    exact congrArg _ he
  · simp [signAt, mem_move, hx]

theorem w_move (β : ℝ) (D : Finset Site) (z : Site → ℝ) (a : Site) (b : Assignment D) :
    w β z (moveSigns a D b) = w β (fun x => z (a + x)) b := by
  rw [w, w, energy, energy, ← sum_move_incident]
  simp only [value, target, add_assoc, signAt_move]

theorem mass_move (β : ℝ) (D : Finset Site) (z : Site → ℝ) (a : Site) :
    mass β (move a D) z = mass β D (fun x => z (a + x)) := by
  rw [mass, mass, ← Equiv.sum_comp (moveSigns a D)]
  simp only [w_move]

theorem prob_move (β : ℝ) (D : Finset Site) (z : Site → ℝ) (a : Site) (b : Assignment D) :
    prob β z (moveSigns a D b) = prob β (fun x => z (a + x)) b := by
  rw [prob, prob, mass_move, w_move]

theorem plus_move (β : ℝ) (D : Finset Site) (z : Site → ℝ) (a x : Site) :
    plus β (move a D) z (a + x) = plus β D (fun y => z (a + y)) x := by
  rw [plus, plus, ← Equiv.sum_comp (moveSigns a D)]
  simp only [prob_move, signAt_move, withExterior, mem_move]
  rfl

def moveSquare (a : Site) (D : Finset Site) :
    (↥D → I) ≃ᵐ (↥(move a D) → I) :=
  MeasurableEquiv.piCongrLeft (fun _ => I) (moveIndex a D)

theorem moveSquare_apply (a : Site) (D : Finset Site) (u : ↥D → I) (i : ↥D) :
    moveSquare a D u (moveIndex a D i) = u i :=
  MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => I) (moveIndex a D) u i

theorem continuous_moveSquare (a : Site) (D : Finset Site) : Continuous (moveSquare a D) := by
  apply continuous_pi
  intro j
  obtain ⟨i, rfl⟩ := (moveIndex a D).surjective j
  simp only [moveSquare_apply]
  exact continuous_apply i

theorem profile_move (D : Finset Site) (ρ c : Site → ℝ) (a : Site) (u : ↥D → I) (x : Site) :
    profile ρ c (moveSquare a D u) (a + x) =
      profile (fun y => ρ (a + y)) (fun y => c (a + y)) u x := by
  by_cases hx : x ∈ D
  · rw [Amplitude.profile_in _ _ _ ((mem_move a x).mpr hx), Amplitude.profile_in _ _ _ hx]
    exact congrArg (fun t : I => ρ (a + x) * Real.sqrt t.val) (moveSquare_apply a D u ⟨x, hx⟩)
  · simp [profile, mem_move, hx]

theorem otherBlock_move (a : Site) (D : Finset Site) (u : ↥D → I) :
    otherBlock (moveSquare a D u) = moveSquare a D (otherBlock u) := by
  funext j
  obtain ⟨i, rfl⟩ := (moveIndex a D).surjective j
  rw [moveSquare_apply]
  simp only [otherBlock, Function.comp_apply, moveSquare_apply]

theorem aligned_move (β : ℝ) (D : Finset Site) (ρ : Site → ℝ) (a : Site) (u : ↥D → I) :
    Amplitude.aligned β (move a D) ρ (moveSquare a D u) =
      Amplitude.aligned β D (fun y => ρ (a + y)) u := by
  simp only [Amplitude.aligned, Amplitude.density, mass_move, otherBlock_move, profile_move]
  rfl

theorem integral_squareLaw_move (β : ℝ) (D : Finset Site) (ρ : Site → ℝ) (a : Site)
    (F : C(↥(move a D) → I, ℝ)) :
    (∫ x, F x ∂(squareLaw β (move a D) ρ).toMeasure) =
      ∫ u, F (moveSquare a D u) ∂(squareLaw β D (fun y => ρ (a + y))).toMeasure := by
  let G := F.comp ⟨_, continuous_moveSquare a D⟩
  have hp : MeasurePreserving (moveSquare a D) (prior D) (prior (move a D)) :=
    measurePreserving_piCongrLeft (fun _ => amplitudePrior) (moveIndex a D)
  refine (integral_squareLaw β _ ρ F).trans (Eq.trans ?_
    (integral_squareLaw β D (fun y => ρ (a + y)) G).symm)
  rw [Amplitude.mean, Amplitude.mean, ← hp.integral_comp' (fun x => F x *
    Amplitude.aligned β (move a D) ρ x), ← hp.integral_comp' (Amplitude.aligned β (move a D) ρ)]
  simp only [aligned_move, G, ContinuousMap.comp_apply, ContinuousMap.coe_mk]

theorem bias_move (β : ℝ) (D : Finset Site) (ρ : Site → ℝ) (i : ↥D) (a : Site) :
    bias β (move a D) ρ ⟨a + i.val, (mem_move a i.val).mpr i.property⟩ =
      bias β D (fun x => ρ (a + x)) i := by
  let F : C(↥(move a D) → I, ℝ) := ⟨_, continuous_balance.comp (continuous_apply (moveIndex a D i))⟩
  refine (integral_squareLaw_move β D ρ a F).trans ?_
  simp only [F, ContinuousMap.coe_mk, Function.comp_apply, moveSquare_apply, bias]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
end
