module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Short
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Smooth

/-! The null contracted descendant gives the raw Ward identity by radial
adjunction. In an exterior chart this identity is the insertion divergence. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Critical QFTInfra.Foundation QFTInfra.CFT Stress
open Stress.Insertion.Radial Stress.Insertion.Radial.Mirror
open Stress.Visible.Spin (Family)
open Equator.Rigid.Special.Parity (rotate)
open Stress.Geometry
open scoped InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ q : ℝ}
    (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hg : Gain (spin G) Δ q) (hq : 2 < q) (v : Family (Space G Δ))
    (hs : ∀ i j, v i j = v j i) (ht : ∑ i, v i i = 0)
    (hr : ∀ B : Tensor, B.transpose * B = 1 → ∀ i j,
      spatial G Δ B (v i j) = rotate B v i j)
    (hi : ∀ i j, Internal (v i j)) (he : ∀ i j, Eigen G Δ 3 (v i j))

include hc hb hg hq hs ht hr hi he

private theorem raw_divergence (b : Fin 3) (p : Raw) :
    (∑ a, ⟪v a b,K₀ G Δ a p⟫_ℝ) = 0 := by
  obtain ⟨r,ha⟩ := exists_regular
  have hz := congrArg (fun u => ⟪u,lift G Δ p⟫_ℝ) (short hc hb hg hq v hs ht hr hi he ha b)
  have hflow (a : Fin 3) := he a b r ha.radius
  simp only [sum_inner, inner_zero_left, raised_adjoint hc hb (transverse_bound hc hb) ha,
    hflow, real_inner_smul_left, ← Finset.mul_sum] at hz
  exact (mul_eq_zero.mp hz).resolve_left (Real.rpow_pos_of_pos ha.radius.1 _).ne'

/-- The evaluation of a dimension-three tensor has zero divergence at separated points. -/
theorem exterior {n : ℕ} (l : Fin n → Fin 2) {x : Point 2} {y : Config 2 n}
    (hd : Function.Injective (Fin.cons x y)) (b : Fin 3) :
    (∑ a, fderiv ℝ (fun z => evaluate G Δ l z y (v a b)) x (axis a)) = 0 := by
  obtain ⟨r, hpos, hchart⟩ := has_scale hd
  have hm := magnify_injective (p := (x,y)) hpos (Fin.cons_injective_iff.mp hd).2
  have hv := raw_divergence hc hb hg hq v hs ht hr hi he b (raw (external l hm hchart))
  simp only [K₀, lin_raw, Word.K, external] at hv
  have hderiv (a : Fin 3) := evaluate_derivative hc hb (he a b) l hd hpos hchart a
  simp only [hderiv, ← Finset.mul_sum, hv, mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
