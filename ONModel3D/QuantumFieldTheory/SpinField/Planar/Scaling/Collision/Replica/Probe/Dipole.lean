module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe.Dipole.Ginibre
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe.Edge

/-! The direct dipole has coefficient one in the two orientations.
Across layers it costs at most the product of the two new endpoint
weights, as do the terms with both legs paired to the external word. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe

open NonGaussian.Bridge

variable {I E : Type} [Fintype I] [Fintype E] {g : NonGaussian.Bridge.Graph I E}
    {v : I → ℝ} {hv : 0 ≤ v} {a b : I → ℝ} {r : ℝ} {P N : List (Bool × I)}
    {S : Set I} {x y : Bool × I}

theorem response_dipole_upper (hf : Frame g v hv a b r P N S) (hx : x.2 ∈ S) (hy : y.2 ∈ S) :
    insert g v P N (fun z => word (spin z) [x] [y]) ≤
      response (double g v hv) 1 x y * physical g v P N +
        mass g v * ((P.length + N.length + 1).factorial : ℝ) * load a b P N * r ^ 2 := by
  have h := hf.one hy hx
  rw [response_comm] at h
  rw [insert_word]
  exact (div_le_div_of_nonneg_right (add_le_add (hf.one hx hy) h) zero_le_two).trans_eq
    (add_self_div_two _)

theorem cross_dipole_upper (hf : Frame g v hv a b r P N S) (hx : x.2 ∈ S) (hy : y.2 ∈ S)
    (hxy : x.1 ≠ y.1) :
    insert g v P N (fun z => word (spin z) [x] [y]) ≤
      mass g v * (2 * ((P.length + N.length + 1).factorial : ℝ)) * load a b P N * r ^ 2 := by
  have hd := hf.pair x y hx hy
  rw [ite_eq_right hxy, zero_add] at hd
  have hp := mul_le_mul hd hf.old_le_sum (physical_nonneg g hv P N) (sq_nonneg r)
  refine (response_dipole_upper hf hx hy).trans ((add_le_add hp le_rfl).trans_eq ?_)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe
