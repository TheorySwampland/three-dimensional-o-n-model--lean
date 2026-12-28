module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer.Step

/-! # Changing the radial buffers on either side of the insertion -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {ι : Type} [Fintype ι] {t u : ℝ} {Δ : ℝ}
  {G : ScalarStressKernel 2 (Fin 2)} {z : Point 2}

abbrev reduce (ht : 0 < t) (ht' : t ≤ 1) (a : Word) : Word :=
  let h := a.good.shrink ht ht'
  ⟨a.length, a.label, t • a.point, h.1, h.2.1, h.2.2⟩

theorem weight_scale (Δ : ℝ) (ht : 0 < t) (ht' : t ≤ 1) (a : Word) :
    weight Δ (reduce ht ht' a) = energy Δ a.length t * weight Δ a := by
  simp only [weight, reduce, Pi.smul_apply, mass_scale Δ ht, Finset.prod_mul_distrib,
    Fin.prod_const, energy]

theorem basis_scale (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ)
    (ht : 0 < t) (ht' : t ≤ 1) (a : Word) :
    basis G Δ (reduce ht ht' a) = weight Δ a • orbit G Δ t a := by
  rw [basis, weight_scale Δ ht ht', mul_comm, mul_smul, orbit, scaled, vector_eq_state]

theorem scale_bound (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (ht : 0 < t) (ht' : t ≤ 1) (w : ι → Word) (c : ι → ℝ) :
    ‖combine (reduce ht ht' ∘ w) c (basis G Δ)‖ ≤ ‖combine w c (basis G Δ)‖ := by
  simp only [combine, Function.comp_apply, basis_scale, ← mul_smul]
  unfold basis
  simp only [← mul_smul]
  exact contraction hc hb w (fun j => c j * weight Δ (w j)) ht ht'

private theorem realize_points {n : ℕ} (y : Config 2 n) (z : Point 2)
    (hs : t * shrink * u = 1/16) :
    t • (Fin.cons z (shrink • (u • y)) : Config 2 (n+1)) =
      Fin.cons (t • z) ((1/16 : ℝ) • y) := by
  funext k
  cases k using Fin.cases with
  | zero => simp
  | succ k => simp only [Pi.smul_apply, Fin.cons_succ, smul_smul, ← mul_assoc, hs]

theorem basis_insert (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (hz : radius z = 1/2)
    (i : Fin 2) (a : Word) (ht : 0 < t) (ht' : t ≤ 1) (hu : 0 < u) (hu' : u ≤ 1)
    (hs : t * shrink * u = 1/16) :
    basis G Δ (reduce ht ht' (step hz i (reduce hu hu' a))) =
      (mass Δ (t • z) * energy Δ a.length (1/16) * weight Δ a) •
        state G Δ (Fin.cons i a.label) (Fin.cons (t • z) ((1/16:ℝ) • a.point)) := by
  rw [basis, vector_eq_state]
  let x := t • (Fin.cons z (shrink • (u • a.point)) : Config 2 (a.length+1))
  change (∏ k, mass Δ (x k)) • state G Δ (Fin.cons i a.label) x = _
  rw [show x = _ from realize_points a.point z hs, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Pi.smul_apply,
    mass_scale Δ (by norm_num : (0:ℝ) < 1/16), Finset.prod_mul_distrib,
    Fin.prod_const, weight, energy, mul_assoc]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer
end
