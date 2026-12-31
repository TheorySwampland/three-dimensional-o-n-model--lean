module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Ordinary.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Real.Dense

/-! The residue has the ordinary dilation law even before the
formal magnetic eigenvalue has been chosen. Thus it suffices to
identify correlations on a lattice with spacing at least two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Ordinary

open Critical Reference Filter Finset
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Stress.Fixed.Construction.Mesh.Root (embed)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue)
open Equator.Rigid (normalizedKernel)
open Selection.Return.Local
open Smooth (Label totalEnergy kernel separated sites positions Region Available)
open Response (letterIntegral separated_smul siteRow embed_dilate lattice_gap)
open QFTInfra.Foundation (Config radius)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r q : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ) (ha : Available s) (P : Fin q → Label s)

local notation "b" => (width m:ℝ)
local notation "τ" => residue a.drift M a.experiment.zero
local notation "K" => normalizedKernel Q

include ha in
theorem grid_limit {x : Region q} (hx : x ∈ separated q) :
    Tendsto (fun n => (b^totalEnergy P)^n * letterIntegral v (fun i => letter (P i))
      (sites (Smooth.Grid.snap (width m) n x))) atTop (𝓝 (τ (kernel a M P x))) :=
  (Smooth.kernel_tendsto a M ha P (residue a.drift M a.experiment.zero).toLinearMap hx).congr
    (fun n => grid a M P n _)

include ha in
theorem power {x : Region q} (hx : x ∈ separated q) (d : ℕ) :
    (b^d)^totalEnergy P * τ (kernel a M P ((b^d) • x)) = τ (kernel a M P x) := by
  have hb : 0 < b := Nat.cast_pos.mpr (width_pos m)
  rw [← Real.rpow_natCast_mul hb.le,mul_comm (d:ℝ),Real.rpow_mul_natCast hb.le]
  have hl := (grid_limit a M ha P (separated_smul hx (pow_pos hb d).ne')).const_mul
    ((b^totalEnergy P)^d)
  have hr := (grid_limit a M ha P hx).comp (tendsto_add_atTop_nat d)
  refine tendsto_nhds_unique hl (hr.congr fun n => ?_)
  have he : Smooth.Grid.snap (width m) n ((b^d) • x) =
      Smooth.Grid.snap (width m) (n+d) x := by
    funext i
    simp only [Smooth.Grid.snap,Pi.smul_apply,smul_eq_mul,pow_add,mul_assoc]
  rw [Function.comp_apply,he,pow_add,← mul_assoc,mul_comm ((b^totalEnergy P)^n)]

theorem physical_power (w : Radial.System Q Δ) (k : Fin q → Fin 2)
    {x : Config 2 q} (hx : Function.Injective x) {t : ℝ} (ht : 0 < t) :
    t^((q:ℝ)*Δ) * K q k (t • x) = K q k x := by
  have h := Stress.Insertion.Radial.dilate_spin w.geometry.conformal k hx 0 ht
  simp only [Matrix.one_mulVec,add_zero,Stress.Insertion.Radial.spin,Stress.magneticExtension_spin,neg_mul,Real.rpow_neg ht.le] at h
  exact (congrArg (t^((q:ℝ)*Δ) * ·) h).trans
    (mul_inv_cancel_left₀ (Real.rpow_pos_of_pos ht _).ne' _)

include ha in
theorem dense (k : Fin q → Fin 2) (hP : totalEnergy P = (q:ℝ)*Δ)
    (h : ∀ y : Fin q → Site, Function.Injective y →
      (∀ i j, i ≠ j → 2 ≤ radius (embed (y i)-embed (y j))) →
      τ (kernel a M P (siteRow y)) = K q k (fun i => embed (y i)))
    {x : Region q} (hx : x ∈ separated q) :
    τ (kernel a M P x) = K q k (positions x) := by
  have hb : 1 < width m := by exact_mod_cast (one_lt_two.trans v.wide)
  have hb' : 0 < b := Nat.cast_pos.mpr (width_pos m)
  let Y n := Smooth.Grid.snap (width m) n x
  let X n := Smooth.Grid.point (width m) n (Y n)
  have ht : Tendsto X atTop (𝓝 x) := Smooth.Grid.point_snap_tendsto hb x
  have hl := ((Smooth.kernel_smooth a M ha P (residue a.drift M a.experiment.zero).toLinearMap).continuousOn.continuousAt
    (Smooth.open_separated.mem_nhds hx)).tendsto.comp ht
  have ht' : Tendsto (fun n => positions (X n)) atTop (𝓝 (positions x)) :=
    tendsto_pi_nhds.mpr fun i => ((Smooth.continuous_positions i).tendsto x).comp ht
  have hr := (v.system.geometry.continuous q k (positions x) hx).tendsto.comp ht'
  refine tendsto_nhds_unique hl (hr.congr' ?_)
  filter_upwards [ht.eventually (Smooth.open_separated.mem_nhds hx)] with n hn
  let y := sites (Y n)
  let z := fun i => width m • y i
  have he : (b^n) • X n = siteRow y := by
    funext i
    change b^n * ((Y n i:ℝ) / b^n) = (Y n i:ℝ)
    exact mul_div_cancel₀ _ (pow_pos hb' n).ne'
  have hy : Function.Injective y := by
    have hh := separated_smul hn (pow_pos hb' n).ne'
    rw [he] at hh
    intro i j hij
    apply hh
    funext t
    change (y i t : ℝ) = y j t
    rw [hij]
  have hg (i j) (hij : i ≠ j) : 2 ≤ radius (embed (z i)-embed (z j)) := by
    dsimp only [z]
    rw [embed_dilate,embed_dilate,← smul_sub,Stress.Geometry.radius_smul hb'.le]
    exact v.wide.le.trans (le_mul_of_one_le_right hb'.le (lattice_gap (hy.ne hij)))
  have hz : Function.Injective z := by
    intro i j hij
    have h₀ := congrArg embed hij
    dsimp only [z] at h₀
    rw [embed_dilate,embed_dilate] at h₀
    have h₁ := smul_right_injective _ hb'.ne' h₀
    apply hy
    funext t
    exact_mod_cast (show (y i t:ℝ) = y j t from congrFun h₁ t)
  have hrow : (b^(n+1)) • X n = siteRow z := by
    rw [pow_succ',mul_smul,he]
    funext i
    exact congrFun (embed_dilate (y i.1) (width m)).symm i.2
  have hpos : (b^(n+1)) • positions (X n) = (fun i => embed (z i)) :=
    funext fun i => funext fun j => congrFun hrow (i,j)
  change K q k (positions (X n)) = τ (kernel a M P (X n))
  rw [← power a M ha P hn (n+1),hP,hrow,h z hz hg,← hpos]
  exact (physical_power v.system k hn (pow_pos hb' (n+1))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Ordinary
end
