module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer.Narrow

/-! # The normalized point word and a symmetric insertion step -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {z : Point 2} {Δ : ℝ} {G : ScalarStressKernel 2 (Fin 2)}

theorem cons_good {n : ℕ} {x : Config 2 n} (hx : Good x) {y : Point 2} (hy : y ≠ 0)
    (hy' : radius y < 1) (hr : ∀ k, radius (x k) < radius y) : Good (Fin.cons y x) := by
  refine ⟨Fin.cons_injective_iff.mpr ⟨?_, hx.1⟩, ?_, ?_⟩
  · rintro ⟨k, hk⟩
    exact (hr k).ne (congrArg radius hk)
  · intro i
    cases i using Fin.cases with
    | zero => rwa [Fin.cons_zero]
    | succ k => rw [Fin.cons_succ]; exact hx.2.1 k
  · intro i
    cases i using Fin.cases with
    | zero => rwa [Fin.cons_zero]
    | succ k => rw [Fin.cons_succ]; exact hx.2.2 k

abbrev step (hz : radius z = 1/2) (i : Fin 2) (a : Word) : Word :=
  let h := cons_good (a.good.shrink shrink_pos shrink_le) (z_ne hz) (by rw [hz]; norm_num)
    (fun k => by
      rw [Pi.smul_apply, radius_smul shrink_pos.le, hz]
      unfold shrink
      linarith only [a.inside k])
  ⟨a.length+1, Fin.cons i a.label, Fin.cons z (shrink • a.point), h.1, h.2.1, h.2.2⟩

theorem small_step (hz : radius z = 1/2) (i : Fin 2) (a : Word)
    (k : Fin (step hz i a).length) : radius ((step hz i a).point k) ≤ 1/2 := by
  suffices ∀ j : Fin (a.length+1),
      radius ((Fin.cons z (shrink • a.point) : Config 2 (a.length+1)) j) ≤ 1/2 from this k
  intro k
  cases k using Fin.cases with
  | zero => rw [Fin.cons_zero, hz]
  | succ k =>
    rw [Fin.cons_succ, Pi.smul_apply, radius_smul shrink_pos.le]
    unfold shrink
    linarith only [a.inside k]

/-- A factor of the magnetic dimension at every point of the cylinder. -/
def weight (Δ : ℝ) (a : Word) : ℝ := ∏ k, mass Δ (a.point k)

theorem weight_pos (Δ : ℝ) (a : Word) : 0 < weight Δ a :=
  Finset.prod_pos fun k _ => mass_pos Δ (a.nonzero k)

theorem weight_sq (Δ : ℝ) (a : Word) : weight Δ a ^ 2 = a.scale Δ := by
  simp only [weight, ← Finset.prod_pow, mass_sq, Word.scale]

theorem weight_step (Δ : ℝ) (hz : radius z = 1/2) (i : Fin 2) (a : Word) :
    weight Δ (step hz i a) = mass Δ z * energy Δ a.length shrink * weight Δ a := by
  simp only [weight, step]
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Pi.smul_apply, mass_scale Δ shrink_pos,
    Finset.prod_mul_distrib, Fin.prod_const, energy, mul_assoc]

def basis (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (a : Word) : Space G Δ :=
  weight Δ a • vector G Δ a


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer
end
