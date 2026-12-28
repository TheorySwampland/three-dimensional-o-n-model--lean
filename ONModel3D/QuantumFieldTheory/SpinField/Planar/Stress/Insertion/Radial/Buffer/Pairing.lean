module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer.Move

/-! # Reflection symmetry of the buffered insertion on point words -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ} {m n : ℕ} {z : Point 2}

/-- The normalized cylinder correlation. -/
def cylinder (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (l : Fin n → Fin 2)
    (x : Config 2 n) : ℝ :=
  (∏ j, mass Δ (x j)) * spin G n l x

theorem cylinder_reindex (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    {x : Config 2 n} (hx : Function.Injective x) (e : Fin m ≃ Fin n) :
    cylinder G Δ (l ∘ e) (x ∘ e) = cylinder G Δ l x := by
  rw [cylinder, cylinder, reindex hc l hx e]
  exact congrArg (· * spin G n l x) (e.prod_comp (fun j => mass Δ (x j)))

theorem cylinder_scale (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    {x : Config 2 n} (hx : Function.Injective x) {t : ℝ} (ht : 0 < t) :
    cylinder G Δ l (fun k => t • (1 : Tensor).mulVec (x k) + 0) = cylinder G Δ l x := by
  rw [cylinder, cylinder, dilate_spin hc l hx 0 ht]
  simp only [Matrix.one_mulVec, add_zero, mass_scale Δ ht, Finset.prod_mul_distrib,
    Fin.prod_const]
  change energy Δ n t * _ * _ = _
  rw [energy_eq Δ n ht, neg_mul, Real.rpow_neg ht.le]
  have hp := (Real.rpow_pos_of_pos ht ((n:ℝ)*Δ)).ne'
  field_simp

theorem basis_inner (hc : G.IsConformal (fun _ => Δ)) (a b : Word) :
    ⟪basis G Δ a, basis G Δ b⟫_ℝ =
      cylinder G Δ (Fin.append a.label b.label) (Fin.append a.outer b.point) := by
  have he : (∏ i, mass Δ (a.outer i)) = (weight Δ a)⁻¹ := by
    rw [weight, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun i _ => mass_inv Δ (a.nonzero i)
  rw [basis, basis, real_inner_smul_left, real_inner_smul_right, inner_vector hc,
    pairing, ← weight_sq, cylinder, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, he]
  have ha := (weight_pos Δ a).ne'
  change weight Δ a * (weight Δ b * ((weight Δ a ^ 2)⁻¹ * _)) =
    (weight Δ a)⁻¹ * weight Δ b * _
  field_simp

theorem symmetric (hc : G.IsConformal (fun _ => Δ)) (hz : radius z = 1/2) (i : Fin 2)
    (a b : Word) : ⟪basis G Δ (step hz i a), basis G Δ b⟫_ℝ =
      ⟪basis G Δ a, basis G Δ (step hz i b)⟫_ℝ := by
  rw [basis_inner hc, basis_inner hc,
    ← cylinder_reindex hc _ (a.joint_distinct (step hz i b)) (move a.length b.length),
    move_points hz i a b]
  have hl : Fin.append a.label (step hz i b).label ∘ move a.length b.length =
      Fin.append (step hz i a).label b.label := move_cons _ _ _
  rw [hl, cylinder_scale hc _ ((step hz i a).joint_distinct b) shrink_pos]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer
end
