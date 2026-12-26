module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Joint

/-! Keep the selected dyadic tail in separated readings and in every
packet limit. At each fixed width the lattice limit is taken first.
Only then may the width shrink to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Critical Collision Filter QFTInfra.Foundation
open Return (Tail)
open Cloud (Stage Close points)
open Replica.Free (Dose)
open scoped Topology

def kernel (U : Tail) (ν : State) (z : UnitFn) {k l : ℕ} (x : Fin k → Point 2)
    (y : Fin l → Point 2) : ℝ := limUnder (U.val : Filter ℕ) (Spot.canonical ν z x y)

def list (U : Tail) (ν : State) (z : UnitFn) (P N : List (Point 2)) : ℝ :=
  kernel U ν z P.get N.get

theorem list_ofFn (U : Tail) (ν : State) (z : UnitFn) {k l : ℕ}
    (x : Fin k → Point 2) (y : Fin l → Point 2) :
    list U ν z (List.ofFn x) (List.ofFn y) = kernel U ν z x y := by
  let T := Σ n : ℕ, Fin n → Point 2
  let F : T → T → ℝ := fun a b => kernel U ν z a.2 b.2
  have he {m : ℕ} (u : Fin m → Point 2) :
      (⟨(List.ofFn u).length, (List.ofFn u).get⟩ : T) = ⟨m,u⟩ :=
    Fin.sigma_eq_of_eq_comp_cast List.length_ofFn (funext fun i => List.get_ofFn u i)
  unfold list
  have h := congrArg₂ F (he x) (he y)
  dsimp only [F] at h
  exact h

def Estimate (U : Tail) (ν : State) (z : UnitFn) (X Y : List (Point 2)) (c ε : ℝ) :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ P N, (P ++ N).Nodup → Close δ P X → Close δ N Y →
    |list U ν z P N - c| ≤ ε

def Readout (U : Tail) (ν : State) (z : UnitFn) (X Y : List (Point 2)) (c : ℝ) :=
  ∀ ε : ℝ, 0 < ε → Estimate U ν z X Y c ε

def fine (U : Tail) : Filter Stage := (𝓝[>] (0:ℝ)).curry (U.val : Filter ℕ)

instance (U : Tail) : (fine U).NeBot := by
  refine neBot_iff.mpr fun he => ?_
  have hf : ∀ᶠ _ : Stage in fine U, False := by rw [he]; simp
  change ∀ᶠ _ : ℝ in 𝓝[>] (0:ℝ), ∀ᶠ _ in (U.val : Filter ℕ), False at hf
  obtain ⟨_,h⟩ := hf.exists
  exact (show ∀ᶠ _ in (U.val : Filter ℕ), False from h).exists.elim fun _ => id

def stage (U : Tail) : Ultrafilter Stage := Ultrafilter.of (fine U)

theorem fine_le (U : Tail) : fine U ≤ Cloud.fine :=
  fun _ hs => (eventually_curry_iff.mp hs).mono fun _ h => h.filter_mono U.property

theorem stage_le (U : Tail) : (stage U : Filter Stage) ≤ fine U := Ultrafilter.of_le _

theorem cluster_le (U : Tail) : (stage U : Filter Stage) ≤ Cloud.fine :=
  (stage_le U).trans (fine_le U)

def coeff (U : Tail) (ν : State) (z : UnitFn) (P N : Stage → List Dose) :=
  limUnder (stage U : Filter Stage) (Cloud.value ν z P N)

def joint (U : Tail) (ν : State) (z : UnitFn) (X Y : List (Point 2)) : ℝ :=
  coeff U ν z (points X) (points Y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
end
