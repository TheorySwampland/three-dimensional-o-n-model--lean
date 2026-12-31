module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Ordinary.Ward.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Real.Arc
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Real.Bend
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Real.Ward
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.LinearCombination

/-! The real mixed Ward derivative uses the dimension at each slot.
The special conformal part is a composition of two inversions with
one intervening translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Ordinary.Ward

open Critical Reference Finset Filter
open Letter.Packet.Field Letter.Packet.Field.Plane
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Stress.Fixed.Construction.Mesh.Root (embed)
open QFTInfra.Foundation (Point radius)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Selection.Return.Local
open Smooth (Available Label totalEnergy kernel Region separated positions sites)
open Response (invertedRow inverted_separated)
open scoped Classical Topology ContDiff

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r q : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ) (ha : Available s) (h : Vertex.Joint Q)
    {P : Fin q → Label s} {z : Fin q → space Q Δ} (hz : ∀ i, Scalar (P i) (z i))


local notation "g" => (fun x => residue a.drift M a.experiment.zero (kernel a M P x))
open QFTInfra.CFT (inversion)
open UniqueCFT.Rigidity.Ward (Velocity line_deriv)
open Response (factor factor_zero factor_deriv bentRow bentRow_zero bentRow_deriv
  movingRow movingRow_zero movingRow_deriv)
open scoped Matrix

def product (P : Fin q → Label s) (c : Point 2) (x : Region q) (t : ℝ) :=
  ∏ i, (factor c (positions x i) t)^(P i).energy

theorem product_deriv (P : Fin q → Label s) (c : Point 2) (x : Region q) :
    HasDerivAt (product P c x) (∑ i, (P i).energy * (2*(c ⬝ᵥ positions x i))) 0 := by
  have h (i : Fin q) : HasDerivAt (fun t => (factor c (positions x i) t)^(P i).energy)
      ((P i).energy * (2*(c ⬝ᵥ positions x i))) 0 := by
    refine ((factor_deriv c (positions x i) 0).rpow_const (p := (P i).energy)
      (.inl (by rw [factor_zero]; norm_num))).congr_deriv ?_
    simp only [factor_zero,Real.one_rpow,mul_zero,zero_mul,add_zero,one_mul,mul_comm]
  refine (HasDerivAt.fun_finsetProd (u := univ) (fun i _ => h i)).congr_deriv ?_
  simp only [factor_zero,Real.one_rpow,prod_const_one,one_smul]

include ha h hz

theorem bend {x : Region q} (hx : x ∈ separated q)
    (h₀ : ∀ i, positions x i ≠ 0) (c : Point 2) :
    ∀ᶠ t in 𝓝 (0:ℝ), g (bentRow c x t) = product P c x t * g x := by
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
    funext fun i => congrFun (Response.bend_inversion c (h₀ i.1) t) i.2
  have h₁ : g y = g (invertedRow x) := by
    dsimp only [y]
    rw [Smooth.kernel_translateReal a M ha _ _ (inverted_separated hx)]
  have hv := invert a M ha h hz hy ht
  have hw := invert a M ha h hz hx h₀
  dsimp only at hv hw h₁
  rw [hb,hv,h₁,hw,
    ← mul_assoc,← prod_mul_distrib]
  refine congrArg (· * g x) (prod_congr rfl fun i _ => ?_)
  change radius (t • c + inversion (positions x i))^(2*(P i).energy) *
    radius (positions x i)^(2*(P i).energy) = _
  have hh := (Stress.Geometry.radius_pos (ht i)).le
  have hh' := (Stress.Geometry.radius_pos (h₀ i)).le
  rw [← Response.factor_radius c (h₀ i) t,Real.mul_rpow (sq_nonneg _) (sq_nonneg _),
    Real.rpow_mul hh,Real.rpow_mul hh',Real.rpow_ofNat,Real.rpow_ofNat]

private theorem away_deriv {x : Region q} (hx : x ∈ separated q)
    (h₀ : ∀ i, positions x i ≠ 0) (Y : Velocity) :
    fderiv ℝ g x (Y.motion x) = -(∑ i, (P i).energy * Y.scale (positions x i)) * g x := by
  let d (t : ℝ) := 1+t*Y.a
  have hd : HasDerivAt d Y.a 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const Y.a).const_add 1)
  have hd₀ : d 0 = 1 := by simp [d]
  have hsep : ∀ᶠ t in 𝓝 (0:ℝ), bentRow Y.b x t ∈ separated q :=
    (bentRow_deriv Y.b x).continuousAt.tendsto.eventually
      (Smooth.open_separated.mem_nhds (by rw [bentRow_zero]; exact hx))
  have he : (fun t => d t^totalEnergy P * (g ∘ movingRow Y x) t) =ᶠ[𝓝 (0:ℝ)]
      (fun t => product P Y.b x t * g x) := by
    filter_upwards [hsep,bend a M ha h hz hx h₀ Y.b,
      hd.continuousAt.tendsto.eventually_const_lt (by rw [hd₀]; exact zero_lt_one : 0 < d 0)]
      with t ht h₁ h₂
    exact (scale a M ha h hz ht h₂).trans h₁
  have hg := ((smooth a M ha P).differentiableOn (by simp)).differentiableAt
    (Smooth.open_separated.mem_nhds hx)
  have hc := hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 (movingRow_deriv Y x) (movingRow_zero Y x).symm
  have hleft := (hd.rpow_const (p := totalEnergy P) (.inl (by rw [hd₀]; norm_num))).fun_mul hc
  have hright := (product_deriv P Y.b x).mul_const (g x)
  have heq := hleft.unique (hright.congr_of_eventuallyEq he)
  simp only [Function.comp_apply,movingRow_zero,hd₀,Real.one_rpow,one_mul,mul_one] at heq
  simp only [Velocity.scale,mul_sub,sum_sub_distrib,← sum_mul]
  unfold totalEnergy at heq
  linear_combination heq

theorem deriv {x : Region q} (hx : x ∈ separated q) (Y : Velocity) :
    HasDerivAt (fun t : ℝ => g (x+t • Y.motion x))
      (-(∑ i, (P i).energy * Y.scale (positions x i)) * g x) 0 := by
  obtain ⟨y,hy,h₀⟩ := Response.off_pole x
  have hm : Continuous (fun z : Region q => Y.motion z) := by
    unfold Velocity.motion Velocity.field Velocity.scale UniqueCFT.Rigidity.Profile.place dotProduct
    fun_prop
  have hs : Continuous (fun z : Region q => -(∑ i, (P i).energy * Y.scale (positions z i))) := by
    unfold Velocity.scale positions dotProduct
    fun_prop
  have hf := (smooth a M ha P).contDiffAt (Smooth.open_separated.mem_nhds hx)
  have hleft := ((hf.continuousAt_fderiv (by simp)).clm_apply (hm.continuousAt)).tendsto.comp hy
  have hright := (hs.continuousAt.mul hf.continuousAt).tendsto.comp hy
  refine (line_deriv (hf.differentiableAt (by simp)) _).congr_deriv (tendsto_nhds_unique hleft
    (hright.congr' ?_))
  filter_upwards [h₀,hy.eventually (Smooth.open_separated.mem_nhds hx)] with t ht hsep
  exact (away_deriv a M ha h hz hsep ht Y).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Ordinary.Ward
end
