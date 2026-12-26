module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Polar.Law
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh.Bridge
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Normal.Symmetry

/-! Use two coordinates of the real Gaussian mesh for a complex
trajectory. The deterministic drift is added after accumulating the
centered increments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Polar

open Finset MeasureTheory PhaseDiagram
open scoped ComplexConjugate ENNReal

variable {m : ℕ} {Δ : ℝ} {D : ℂ}

open ProbabilityTheory (gaussianReal)

def planar (v : Fin 2 → ℝ) : ℂ := ⟨v 0, v 1⟩

def shift (Δ : ℝ) (D : ℂ) (v : Fin 2 → ℝ) := (Δ : ℂ) * D + planar v

def position (Δ : ℝ) (D : ℂ) (W : Mesh.Sample m (Fin 2)) (j : Fin m) : ℂ :=
  1 + (time Δ j : ℂ) * D + planar (Mesh.X W (j.val+1))

theorem planar_preserving (Δ : ℝ) :
    MeasurePreserving planar (Mesh.step (Fin 2) Δ) (Normal.gauss Δ 0) := by
  let μ := gaussianReal 0 Δ.toNNReal
  have h : MeasurePreserving Complex.measurableEquivRealProd.symm (μ.prod μ) (Normal.gauss Δ 0) :=
    ⟨Complex.measurableEquivRealProd.symm.measurable, rfl⟩
  exact h.comp (measurePreserving_piFinTwo (α := fun _ => ℝ) (fun _ => μ))

theorem shift_preserving (Δ : ℝ) (D : ℂ) :
    MeasurePreserving (shift Δ D) (Mesh.step (Fin 2) Δ) (Normal.gauss Δ ((Δ:ℂ)*D)) :=
  (Normal.shift Δ _).comp (planar_preserving Δ)

theorem shifts_preserving (m : ℕ) (Δ : ℝ) (D : ℂ) :
    MeasurePreserving (fun W => fun j => shift Δ D (W j)) (Mesh.law m (Fin 2) Δ) (steps m Δ D) :=
  measurePreserving_pi _ _ fun _ => shift_preserving Δ D

theorem sum_planar {I : Type} (s : Finset I) (W : I → Fin 2 → ℝ) :
    ∑ i ∈ s, planar (W i) = planar (∑ i ∈ s, W i) := by
  apply Complex.ext
  · rw [Complex.re_sum]
    exact (Finset.sum_apply 0 s W).symm
  · rw [Complex.im_sum]
    exact (Finset.sum_apply 1 s W).symm

theorem position_eq (Δ : ℝ) (D : ℂ) (W : Mesh.Sample m (Fin 2)) :
    position Δ D W = accum (fun j => shift Δ D (W j)) := by
  funext j
  have he : (univ.filter fun l : Fin m => l ≤ j) = Iic j := by ext l; simp
  have hx : (univ.filter fun l : Fin m => l.val < j.val+1) = Iic j := by
    ext l
    simp only [mem_filter, mem_univ, true_and, mem_Iic]
    omega
  rw [position, accum, he, Mesh.X, hx]
  simp only [shift, sum_add_distrib, sum_const, Fin.card_Iic, nsmul_eq_mul, sum_planar, time]
  push_cast
  ring

theorem increment_position (Δ : ℝ) (D : ℂ) (W : Mesh.Sample m (Fin 2)) (j : Fin m) :
    increment (position Δ D W) j = shift Δ D (W j) := by
  rw [position_eq, increment_accum]

theorem last_position (Δ : ℝ) (D : ℂ) (W : Mesh.Sample m (Fin 2)) :
    last (position Δ D W) =
      1 + ((m * Δ : ℝ) : ℂ) * D + planar (Mesh.X W m) := by
  rw [position_eq, last_accum, Mesh.X_last]
  simp only [shift, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    sum_planar]
  push_cast
  ring

theorem position_preserving (m : ℕ) (Δ : ℝ) (D : ℂ) :
    MeasurePreserving (position Δ D) (Mesh.law m (Fin 2) Δ) (law m Δ D) := by
  have he : position (m := m) Δ D = accum ∘ (fun W => fun j => shift Δ D (W j)) :=
    funext (position_eq Δ D)
  rw [he]
  exact (steps_preserving _ _ _).comp (shifts_preserving m Δ D)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Polar
end
