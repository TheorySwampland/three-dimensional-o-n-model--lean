module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Gram.Smooth
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Scan

/-! Smoothness and linear expansion of the short-pair and separated-triple
cost. The center character and all previously opened legs are unchanged. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram

variable {I E : Type}

theorem Smooth.triple (i j k : I) : Smooth (Response.triple i j k) := by
  have h (a : I) := (Smooth.const (I := I) 1).sub (((Smooth.coord a).pow 2).const_mul 2)
  exact ((h i).mul (h j)).mul (h k)

variable [Fintype I] [Fintype E] (g : Graph I E) (w : I → ℝ) (A : Finset (I × I)) (K t : ℝ)

private noncomputable def nearTerm (a : I × I) : Test I :=
  fun u y => w a.1 * w a.2 * pair (response g 1 a.1 a.2) a.1 a.2 u y

private noncomputable def farTerm (a : I × I × I) : Test I :=
  fun u y => w a.1 * w a.2.1 * w a.2.2 * triple a.1 a.2.1 a.2.2 u y

private theorem near_smooth (a : I × I) : Smooth (nearTerm g w a) :=
  (Smooth.pair (response g 1 a.1 a.2) a.1 a.2).const_mul _

omit [Fintype I] in
private theorem far_smooth (a : I × I × I) : Smooth (farTerm w a) :=
  (Smooth.triple a.1 a.2.1 a.2.2).const_mul _

theorem Smooth.cost : Smooth (Response.cost g w A K t) :=
  (((Smooth.finsetSum A (nearTerm g w) (fun a _ => near_smooth g w a)).const_mul 3).add
    ((Smooth.finsetSum (separated A) (farTerm w)
      (fun a _ => far_smooth w a)).const_mul K⁻¹)).const_mul t

theorem scan_cost (r : I → ℝ) (p : XY.Charge I) (l : List I) :
    scan g (cost g w A K t) r p l =
      t * (3 * (∑ a ∈ A, w a.1 * w a.2 * scan g (pair (response g 1 a.1 a.2) a.1 a.2) r p l) +
        K⁻¹ * ∑ a ∈ separated A, w a.1 * w a.2.1 * w a.2.2 *
          scan g (triple a.1 a.2.1 a.2.2) r p l) := by
  have h₂ := (Smooth.finsetSum A (nearTerm g w) (fun a _ => near_smooth g w a)).const_mul 3
  have h₃ := (Smooth.finsetSum (separated A) (farTerm w) (fun a _ => far_smooth w a)).const_mul K⁻¹
  change scan g (fun u y => t * (3 * (∑ a ∈ A, nearTerm g w a u y) +
    K⁻¹ * ∑ a ∈ separated A, farTerm w a u y)) r p l = _
  rw [scan_const_mul, scan_add g h₂.1 h₃.1, scan_const_mul, scan_const_mul,
    scan_finsetSum g A (nearTerm g w) (fun a _ => (near_smooth g w a).1),
    scan_finsetSum g (separated A) (farTerm w) (fun a _ => (far_smooth w a).1)]
  unfold nearTerm farTerm
  simp only [scan_const_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response
