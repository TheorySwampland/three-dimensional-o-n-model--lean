module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Real.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Tail.Flow
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Inversion, translation, inversion gives the special conformal
curve. Multiplication by an affine scale realizes the full velocity
at the initial time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

open Critical Reference Finset Filter
open Letter.Packet.Field Letter.Packet.Field.Plane
open Letter.Packet.Field.Low (Setup Outer)
open Letter.Packet.Field.Annulus.Symmetry (mem_eigen)
open Letter.Period (StationaryCoordinates)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open QFTInfra.Foundation (Point radius)
open QFTInfra.CFT (inversion)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue)
open Smooth (Available neutral kernel Region separated positions sites)
open scoped Classical Topology ContDiff

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r q : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ) {he : Outer v} {z : Level s he 3} (p : Projection z) (w : Letter.Period.Neutral s)
    (ha : Available s) (h : Vertex.Joint Q) (I : Fin q → Fin r)

local notation "b" => (width m:ℝ)
local notation "g" => neutralKernel a M p w I

open UniqueCFT.Rigidity.Ward (Velocity)
open Stress.Geometry (radius_sq radius_pos)
open scoped Matrix

theorem factor_zero (c y : Point 2) : factor c y 0 = 1 := by simp [factor]

private theorem factor_radius (c : Point 2) {y : Point 2} (hy : y ≠ 0) (t : ℝ) :
    radius (t • c + inversion y)^2 * radius y^2 = factor c y t := by
  have hn := pow_ne_zero 2 (radius_pos hy).ne'
  rw [radius_sq] at hn
  rw [radius_sq,radius_sq,show inversion y = (radius y^2)⁻¹ • y from rfl,radius_sq]
  simp only [factor,add_dotProduct,dotProduct_add,dotProduct_smul,smul_dotProduct,smul_eq_mul,
    dotProduct_comm y c]
  field_simp
  ring

private theorem bend_inversion (c : Point 2) {y : Point 2} (hy : y ≠ 0) (t : ℝ) :
    bend c y t = inversion (t • c + inversion y) := by
  have hn := pow_ne_zero 2 (radius_pos hy).ne'
  have he : y + (t*(y ⬝ᵥ y)) • c = (radius y^2) • (t • c + inversion y) := by
    rw [smul_add,smul_smul,show inversion y = (radius y^2)⁻¹ • y from rfl,
      smul_inv_smul₀ hn,add_comm,← radius_sq,mul_comm t]
  rw [bend,← factor_radius c hy t,he,mul_inv,smul_smul,mul_assoc,inv_mul_cancel₀ hn,mul_one]
  rfl

def bentRow (c : Point 2) (x : Region q) (t : ℝ) : Region q :=
  fun j => bend c (positions x j.1) t j.2

def movingRow (Y : Velocity) (x : Region q) (t : ℝ) : Region q :=
  (1+t*Y.a) • bentRow Y.b x t

theorem bentRow_zero (c : Point 2) (x : Region q) : bentRow c x 0 = x := by
  funext i
  rw [bentRow,bend_zero]
  rfl

theorem movingRow_zero (Y : Velocity) (x : Region q) : movingRow Y x 0 = x := by
  rw [movingRow,bentRow_zero,zero_mul,add_zero,one_smul]

theorem bentRow_deriv (c : Point 2) (x : Region q) :
    HasDerivAt (bentRow c x) ((⟨0,c⟩ : Velocity).motion x) 0 := by
  refine hasDerivAt_pi.mpr fun i => ?_
  have h := bend_deriv c (positions x i.1) (t := 0) (by rw [factor_zero]; exact one_ne_zero)
  rw [bend_zero] at h
  exact hasDerivAt_pi.mp h i.2

theorem movingRow_deriv (Y : Velocity) (x : Region q) :
    HasDerivAt (movingRow Y x) (Y.motion x) 0 := by
  have ht := (((hasDerivAt_id' (0:ℝ)).mul_const Y.a).const_add 1).fun_smul (bentRow_deriv Y.b x)
  refine ht.congr_deriv ?_
  rw [bentRow_zero,zero_mul,add_zero,one_smul,one_mul]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Velocity.motion,Velocity.field,Velocity.scale,
    UniqueCFT.Rigidity.Profile.place]
  ring

def factorProduct (c : Point 2) (x : Region q) (t : ℝ) :=
  ∏ i, (factor c (positions x i) t)^3

theorem factorProduct_deriv (c : Point 2) (x : Region q) :
    HasDerivAt (factorProduct c x) (3*∑ i, 2*(c ⬝ᵥ positions x i)) 0 := by
  have h (i : Fin q) : HasDerivAt (fun t => (factor c (positions x i) t)^3)
      (3*(2*(c ⬝ᵥ positions x i))) 0 := by
    refine ((factor_deriv c (positions x i) 0).fun_pow 3).congr_deriv ?_
    norm_num [factor_zero]
  refine (HasDerivAt.fun_finsetProd (u := univ) (fun i _ => h i)).congr_deriv ?_
  simp only [factor_zero,one_pow,prod_const_one,one_smul,Finset.mul_sum]

include ha h in
theorem neutral_bend {x : Region q} (hx : x ∈ separated q)
    (h₀ : ∀ i, positions x i ≠ 0) (c : Point 2) :
    ∀ᶠ t in 𝓝 (0:ℝ), g (bentRow c x t) = factorProduct c x t * g x := by
  have he : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, t • c + inversion (positions x i) ≠ 0 := by
    refine eventually_all.mpr fun i => ?_
    have ht : Continuous (fun t : ℝ => t • c + inversion (positions x i)) := by fun_prop
    exact (ht.tendsto 0).eventually (isOpen_ne.mem_nhds (by
      rw [zero_smul,zero_add]
      exact Current.SpinOne.inversion_nonzero (h₀ i)))
  filter_upwards [he] with t ht
  let y := Smooth.translateReal (t • c) (invertedRow x)
  have hy : y ∈ separated q := Smooth.separated_translateReal _ (inverted_separated hx)
  have hb : bentRow c x t = invertedRow y :=
    funext fun i => congrFun (bend_inversion c (h₀ i.1) t) i.2
  have h₁ : g y = g (invertedRow x) := neutral_translate a M p w ha I (inverted_separated hx) _
  rw [hb,neutral_inversion a M p w ha h I hy ht,h₁,neutral_inversion a M p w ha h I hx h₀,
    ← mul_assoc,← prod_mul_distrib]
  refine congrArg (· * g x) (prod_congr rfl fun i _ => ?_)
  change radius (t • c + inversion (positions x i))^6 * radius (positions x i)^6 = _
  rw [← factor_radius c (h₀ i) t,mul_pow,← pow_mul,← pow_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
