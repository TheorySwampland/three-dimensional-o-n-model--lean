module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Entropy.Move.Definition

/-! # Coordinate planes under the two normal reflections -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2 IsReflectionPositiveState shift translate)
open scoped Topology

namespace Move

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open WallGate

open OrderedPhase.Wall (MapsBonds axisReflection_mapsBonds diagonalReflection_mapsBonds)
open QFTInfra.LatticeMaximalCorrelation (axisReflection diagonalReflection)

def Preserves (θ : Site → Site) : Prop :=
  ∀ p : Fin 3 × ℤ, ∃ q : Fin 3 × ℤ, ∀ x : Site, x p.1 = p.2 → θ x q.1 = q.2

theorem Preserves.flat {θ : Site → Site} (hθ : Preserves θ) {A : Finset Site} {J : ℕ}
    (hA : Door.Flat J A) : Door.Flat J (A.image θ) := by
  choose f hf using hθ
  obtain ⟨P,hP,hc⟩ := hA
  refine ⟨P.image f, Finset.card_image_le.trans hP, ?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨p,hp,he⟩ := hc x hx
  exact ⟨f p, Finset.mem_image_of_mem _ hp, hf p x he⟩

theorem preserves_shift (v : Site) : Preserves (v + ·) := by
  rintro ⟨i,b⟩
  exact ⟨(i,v i + b),fun x hx => congrArg (v i + ·) hx⟩

structure Cubic (N : Normal) : Prop where
  maps : ∀ h : ℤ, MapsBonds (N.mirror h)
  preserves : ∀ h : ℤ, Preserves (N.mirror h)

theorem cubic_axis (i : Fin 3) : Cubic (Normal.axis i) := by
  constructor
  · intro h
    rw [Normal.axis_mirror]
    exact axisReflection_mapsBonds i h
  · intro h
    rw [Normal.axis_mirror]
    rintro ⟨k,b⟩
    by_cases hk : k = i
    · subst k
      refine ⟨(i,h-b),?_⟩
      intro x hx
      change x i = b at hx
      simp [axisReflection,hx]
    · refine ⟨(k,b),?_⟩
      intro x hx
      simpa [axisReflection,hk] using hx

theorem cubic_diag {i j : Fin 3} (hij : i ≠ j) {ε : ℤ} (he : ε = 1 ∨ ε = -1) :
    Cubic (Normal.diag i j hij ε he) := by
  let N := Normal.diag i j hij ε he
  constructor
  · intro h
    have hm : MapsBonds (N.mirror 0) := by
      rw [show N = Normal.diag i j hij ε he from rfl, Normal.diag_mirror]
      exact diagonalReflection_mapsBonds i j hij ε he
    have hh : N.mirror h = fun x => h • N.v + N.mirror 0 x := by
      funext x
      rw [N.mirror_eq, N.mirror_zero]
    change MapsBonds (N.mirror h)
    rw [hh]
    exact hm.add_left _
  · intro h
    rw [Normal.diag_mirror]
    rintro ⟨k,b⟩
    by_cases hi : k = i
    · subst k
      refine ⟨(j,ε*(h-b)),?_⟩
      intro x hx
      change x i = b at hx
      simp [diagonalReflection,hij.symm,hx]
    by_cases hj : k = j
    · subst k
      refine ⟨(i,h - ε*b),?_⟩
      intro x hx
      change x j = b at hx
      simp [diagonalReflection,hx]
    · refine ⟨(k,b),?_⟩
      intro x hx
      simpa [diagonalReflection,hi,hj] using hx

end Move

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse
end
