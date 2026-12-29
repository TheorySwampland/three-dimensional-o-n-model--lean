module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Norms of tables on spheres. The price of all images controls the norm on
every much larger sphere, and pairings satisfy the Cauchy inequality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric Matrix
open Stress (magneticExtension)
open Equator.Rigid (normalizedKernel)

namespace Table

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {M r ρ S Δ s : ℝ} {X Y Z : Table} {c v : Point 2} {U : Set (Point 2)}

theorem inner_ball (c : Point 2) (r : ℝ) : Inner c r ⊆ Ball c r := fun _ hx => hx.2

theorem inner_mono (h : r ≤ ρ) : Inner c r ⊆ Inner c ρ := fun _ hx => ⟨hx.1,hx.2.trans_le h⟩

/-- The price of all images bounds the norm of a table on a larger sphere. -/
theorem sphere_bound (hν : IsFreeBoundaryState betaChi ν) : ∃ C : ℝ, 0 < C ∧
    ∀ {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}, IsRawField F → p ≠ 0 →
      Q ∈ clusterLaws ν F p → ∀ {Δ : ℝ},
      (magneticExtension (normalizedKernel Q)).IsConformal (fun _ => Δ) →
      ∀ {X : Table} {c : Point 2} {r ρ M : ℝ}, 0 < r → 1024*r ≤ ρ → (hρ : 0 < ρ) →
        X ∈ Clean (Inner c r) → Moved hν F p Q Δ X c r M →
        value (normalizedKernel Q) (X * act Δ (sphere c ρ hρ) X) ≤ (C*M)^2 := by
  obtain ⟨C,hC,hc⟩ := controlled hν
  refine ⟨C,hC,?_⟩
  intro F p Q hS hp hQ Δ hK X c r ρ M hr hrρ hρ hX hM
  have hσ : (1:ℝ)^2 = 1 := one_pow 2
  have hX' : X ∈ Clean (Inner c ρ) := clean_mono (inner_mono (by linarith only [hrρ,hr])) hX
  rw [value_face hK hρ hσ side_inner hX' hX']
  have hf : Far (face c ρ 1 hρ) c r 1024 := ⟨hr,by norm_num,by rw [face_pole hρ hσ]; exact hrρ⟩
  have hin := act_inside (Δ := Δ) _ (clean_mono (inner_ball c r) hX)
    (hf.relax hr le_rfl (by linarith only [hr])) (face_center hρ hσ)
  have hP := hM _ (face_center hρ hσ) hf
  rw [face_weight hρ hσ,one_mul] at hin hP
  exact (hc hS hp hQ (mul_pos two_pos hr) hin hP).2 _ (by linarith only [hrρ,hr])

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField F) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν F p)
    (hK : (magneticExtension (normalizedKernel Q)).IsConformal fun _ => Δ)

include hν hS hp hQ hK

/-- The Cauchy inequality on a sphere. -/
theorem sphere_cauchy (hρ : 0 < ρ) (hX : X ∈ Clean (Inner c ρ)) (hY : Y ∈ Clean (Inner c ρ)) :
    value (normalizedKernel Q) (X * act Δ (sphere c ρ hρ) Y)^2 ≤
      value (normalizedKernel Q) (X * act Δ (sphere c ρ hρ) X) *
        value (normalizedKernel Q) (Y * act Δ (sphere c ρ hρ) Y) := by
  have hσ : (1:ℝ)^2 = 1 := one_pow 2
  have hpole : (face c ρ 1 hρ).pole ∉ Inner c ρ := fun h => side_inner.pole hρ hσ h rfl
  rw [value_face hK hρ hσ side_inner hX hY,value_face hK hρ hσ side_inner hX hX,
    value_face hK hρ hσ side_inner hY hY]
  refine cauchy hν hS hp hQ hK (clean_act _ hX hpole) (clean_act _ hY hpole)
    (face_side hρ hσ fun x hx => ⟨side_inner.pole hρ hσ hx,(side_inner x hx).2⟩)

omit hν hS hp hQ in
theorem value_place (v : Point 2) (hX : X ∈ Clean U) :
    value (normalizedKernel Q) (place v X) = value (normalizedKernel Q) X := by
  have h := value_isometry hK 1 (by simp) v hX
  simp only [one_mulVec] at h
  exact h

omit hν hS hp hQ hK in
theorem place_reflect (v : Point 2) (s : ℝ) (X : Table) :
    place v (reflect s X) = reflect (s + v 2) (place v X) := by
  rw [place,reflect,reflect,push_push,push_push]
  refine congrArg (fun f => push f _ X) (funext fun x => ?_)
  funext i
  by_cases hi : i = 2
  · subst hi
    change turn s x 2 + v 2 = turn (s + v 2) (x + v) 2
    rw [turn_height,turn_height,Pi.add_apply]
    ring
  · change turn s x i + v i = turn (s + v 2) (x + v) i
    rw [turn,turn,Function.update_of_ne hi,Function.update_of_ne hi,Pi.add_apply]

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius
end
