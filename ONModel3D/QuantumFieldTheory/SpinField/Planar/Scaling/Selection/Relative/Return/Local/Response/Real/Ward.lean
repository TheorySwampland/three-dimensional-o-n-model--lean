module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Real.Bend
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic.LinearCombination

/-! Differentiate the real scalar transformation law. A small common
translation and continuity of the derivative include configurations
having a center at the pole. -/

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

open UniqueCFT.Rigidity.Ward (Velocity line_deriv)
open scoped Matrix

include ha h in
private theorem away_deriv {x : Region q} (hx : x ∈ separated q)
    (h₀ : ∀ i, positions x i ≠ 0) (Y : Velocity) :
    fderiv ℝ g x (Y.motion x) = -(3*∑ i, Y.scale (positions x i)) * g x := by
  let d (t : ℝ) := 1+t*Y.a
  have hd : HasDerivAt d Y.a 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const Y.a).const_add 1)
  have hd₀ : d 0 = 1 := by simp [d]
  have hsep : ∀ᶠ t in 𝓝 (0:ℝ), bentRow Y.b x t ∈ separated q :=
    (bentRow_deriv Y.b x).continuousAt.tendsto.eventually
      (Smooth.open_separated.mem_nhds (by rw [bentRow_zero]; exact hx))
  have he : (fun t => d t^(3*q) * (g ∘ movingRow Y x) t) =ᶠ[𝓝 (0:ℝ)]
      (fun t => factorProduct Y.b x t * g x) := by
    filter_upwards [hsep,neutral_bend a M p w ha h I hx h₀ Y.b,
      hd.continuousAt.tendsto.eventually_const_lt (by rw [hd₀]; exact zero_lt_one : 0 < d 0)]
      with t ht h₁ h₂
    exact (neutral_scale a M p w ha h I ht h₂).trans h₁
  have hg := ((neutral_smooth a M p w ha I).differentiableOn (by simp)).differentiableAt
    (Smooth.open_separated.mem_nhds hx)
  have hc := hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 (movingRow_deriv Y x) (movingRow_zero Y x).symm
  have hleft := (hd.fun_pow (3*q)).fun_mul hc
  have hright := (factorProduct_deriv Y.b x).mul_const (g x)
  have heq := hleft.unique (hright.congr_of_eventuallyEq he)
  simp only [Function.comp_apply,movingRow_zero,hd₀,one_pow,one_mul,mul_one,Nat.cast_mul,Nat.cast_ofNat] at heq
  simp only [Velocity.scale,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  linear_combination heq

private theorem off_pole (x : Region q) :
    ∃ y : ℝ → Region q, Tendsto y (𝓝[>] 0) (𝓝 x) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, positions (y t) i ≠ 0 := by
  let y := fun t : ℝ => Smooth.translateReal (fun _ => t) x
  have hy : Tendsto y (𝓝[>] 0) (𝓝 x) := by
    have hc : Continuous y := by unfold y Smooth.translateReal; fun_prop
    have he : y 0 = x := by funext i; exact zero_add _
    have ht := hc.tendsto 0
    rw [he] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  refine ⟨y,hy,eventually_all.mpr fun i => ?_⟩
  by_cases hi : positions x i = 0
  · filter_upwards [self_mem_nhdsWithin] with t ht he
    have h₁ : t + positions x i 0 = 0 := congrFun he 0
    rw [hi,Pi.zero_apply,add_zero] at h₁
    exact (show (0:ℝ) < t from ht).ne h₁.symm
  exact (((Smooth.continuous_positions i).tendsto x).comp hy).eventually (isOpen_ne.mem_nhds hi)

include ha h in
theorem neutral_deriv {x : Region q} (hx : x ∈ separated q) (Y : Velocity) :
    HasDerivAt (fun t : ℝ => g (x+t • Y.motion x))
      (-(3*∑ i, Y.scale (positions x i)) * g x) 0 := by
  obtain ⟨y,hy,h₀⟩ := off_pole x
  have hm : Continuous (fun z : Region q => Y.motion z) := by
    unfold Velocity.motion Velocity.field Velocity.scale UniqueCFT.Rigidity.Profile.place dotProduct
    fun_prop
  have hs : Continuous (fun z : Region q => -(3*∑ i, Y.scale (positions z i))) := by
    unfold Velocity.scale positions dotProduct
    fun_prop
  have hf := (neutral_smooth a M p w ha I).contDiffAt (Smooth.open_separated.mem_nhds hx)
  have hleft := ((hf.continuousAt_fderiv (by simp)).clm_apply (hm.continuousAt)).tendsto.comp hy
  have hright := (hs.continuousAt.mul hf.continuousAt).tendsto.comp hy
  refine (line_deriv (hf.differentiableAt (by simp)) _).congr_deriv (tendsto_nhds_unique hleft
    (hright.congr' ?_))
  filter_upwards [h₀,hy.eventually (Smooth.open_separated.mem_nhds hx)] with t ht hsep
  exact (away_deriv a M p w ha h I hsep ht Y).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
