module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.GridMagnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Join.Lift
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Cut

/-! Connected estimate for one external dipole and an arbitrary
magnetic cosine at the heated temperature. The remainder replaces
one local slot by an external point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Origin

open Critical Heat Filter NonGaussian StatisticalMechanics.PhaseDiagram XY
open QFTInfra.Foundation (Config Point)
open NonGaussian.Bridge.Arm
open Reheat.Reconstruction.Join (negative residue enlarged)
open Reheat (kernel)
open Stress (position)
open scoped Topology

variable {n : ℕ} {β : ℝ}

theorem lattice (hβ : 0 ≤ β) (l : Fin n → Bool) (x : Fin n → Site) (y z : Site) :
    let f := readCharge (freeState β)
    let d := Kernel.word (y,z)
    let b := Sign.charge l x
    0 ≤ Angle.pair f d b - f d * f b ∧
      Angle.pair f d b - f d * f b ≤ (residue β l x y z + residue β l x z y)/2 := by
  intro f d b
  have he (y z : Site) : f (b * (evaluation y / evaluation z)) ≤
      f b * f (evaluation y / evaluation z) + residue β l x y z := by
    unfold f
    rw [freeState_dipole hβ]
    exact Reheat.Reconstruction.Join.upper hβ l x y z
  have hp : f (d*b) ≤ f b * f d + residue β l x y z := by
    rw [mul_comm d b]
    exact he y z
  have hm : f (d/b) ≤ f b * f d + residue β l x z y := by
    have hi : f (b*d⁻¹) ≤ f b * f d⁻¹ + residue β l x z y := by
      rw [show d⁻¹ = evaluation z / evaluation y from inv_div ..]
      exact he z y
    have hc : f d⁻¹ = f d := readCharge_inv ..
    rw [hc,← div_eq_mul_inv,← show f (b/d)⁻¹ = f (b/d) from readCharge_inv ..,inv_div] at hi
    exact hi
  have hg : 2 * f d * f b ≤ f (d*b) + f (d/b) :=
    freeState_ginibre hβ (NonGaussian.Dipole.local_charge d)
      (Reheat.Reconstruction.Join.local_sign l x)
  unfold Angle.pair
  constructor <;> linarith only [hg,hp,hm]

def residueLimit (P : FieldLaw 2) (l : Fin n → Bool) (X : Config 2 n)
    (y z : Point 2) : ℝ :=
  ∑ i ∈ negative l, Sign.cosine P l (Function.update X i z) * kernel P (X i - y)

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ}
    {T : ℕ → ℝ} {t : ℝ} {P Q : FieldLaw 2} {X : Config 2 n} {y z : Point 2}

theorem residue_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p T t u Q P) (hT : Tendsto T atTop atTop)
    (ht : 0 ≤ t) (l : Fin n → Bool) (hi : Function.Injective X)
    (hy : ∀ i, y ≠ X i) (hz : ∀ i, z ≠ X i) :
    let a := fun i => reciprocal (u i) (h.pos i)
    Tendsto (fun i => (probeUnit ν S p (a i)).val ^ (n+2) *
      residue (temperature betaChi T (u i) t) l (Collision.cell (a i) ∘ X)
        (Collision.cell (a i) y) (Collision.cell (a i) z))
      atTop (𝓝 (residueLimit P l X y z)) := by
  intro a
  have ha : Vanishing a := vanishing_reciprocal h.strict h.pos
  have hb := (Reheat.eventually_band hT ht h.strict.tendsto_atTop).mono fun _ h' =>
    Length.in_band h'
  have hx (w : Point 2) : Tendsto (fun i => position (a i) (Collision.cell (a i) w))
      atTop (𝓝 w) :=
    (Collision.tendsto_rounded w).comp (Ratio.tendsto_atBot_of_vanishing ha)
  have hd (j : Fin n) : Tendsto (fun i =>
      position (a i) (Collision.cell (a i) (X j) - Collision.cell (a i) y))
      atTop (𝓝 (X j - y)) := by
    refine ((hx (X j)).sub (hx y)).congr fun i => ?_
    funext k
    simp only [position,Pi.sub_apply,Int.cast_sub,mul_sub]
  refine (tendsto_finsetSum (negative l) fun j _ =>
    (Sign.grid hν hS hp ha hb h.heated l
      (Reheat.Reconstruction.Join.changed hi hz j)).mul
      (Reheat.tendsto_kernel hν hS hp ha hb h.heated
        (sub_ne_zero.mpr (hy j).symm) (hd j))).congr fun i => ?_
  rw [residue,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Function.comp_update,pow_add]
  exact mul_mul_mul_comm _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Origin
