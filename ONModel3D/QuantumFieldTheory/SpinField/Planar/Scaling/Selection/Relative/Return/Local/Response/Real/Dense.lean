module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Real.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Real.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Kernel.Translate

/-! Dilate the mesh back to integer sites and change all apertures to
a fixed one. Continuity identifies the real neutral kernel at arbitrary
separated centers with a physical insertion moment. -/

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

theorem separated_smul {x : Region q} (hx : x ∈ separated q) {t : ℝ} (ht : t ≠ 0) :
    t • x ∈ separated q := by
  intro i j h
  apply hx
  exact funext fun k => mul_left_cancel₀ ht (congrFun h k)

include ha in
theorem neutral_smooth : ContDiffOn ℝ ∞ g (separated q) :=
  Smooth.kernel_smooth a M ha (fun i => neutral p w (I i))
    (residue a.drift M a.experiment.zero).toLinearMap

include ha in
theorem neutral_translate {x : Region q} (hx : x ∈ separated q) (c : Point 2) :
    g (Smooth.translateReal c x) = g x := by
  rw [neutralKernel,neutralKernel,Smooth.kernel_translateReal a M ha _ c hx]

include ha in
theorem neutral_power {x : Region q} (hx : x ∈ separated q) (d : ℕ) :
    (b^d)^(3*q) * g ((b^d) • x) = g x := by
  have hb : 0 < b := Nat.cast_pos.mpr (width_pos m)
  have hl := (neutral_grid_limit a M p w ha I (separated_smul hx (pow_pos hb d).ne')).const_mul
    ((b^d)^(3*q))
  have hr := (neutral_grid_limit a M p w ha I hx).comp (tendsto_add_atTop_nat d)
  refine tendsto_nhds_unique hl (hr.congr fun n => ?_)
  have he : Smooth.Grid.snap (width m) n ((b^d) • x) =
      Smooth.Grid.snap (width m) (n+d) x := by
    funext i
    simp only [Smooth.Grid.snap,Pi.smul_apply,smul_eq_mul,pow_add,mul_assoc]
  rw [Function.comp_apply,he,pow_add,mul_pow,← mul_assoc,mul_comm ((b^n)^(3*q))]

include ha h in
private theorem neutral_mesh {R : Spacing} (hR : R.val+R.val ≤ 1)
    {x : Region q} (hx : x ∈ separated q) (d : ℕ) {y : Fin q → Site}
    (he : (b^d) • x = siteRow y)
    (hd : ∀ i j, i ≠ j → R.val+R.val ≤ radius (positions x i - positions x j)) :
    g x = insertionMoment v.system h (fun i => s.vector (I i)) (positions x) R := by
  have hb : 1 < b := one_lt_two.trans v.wide
  let D := magnification m d
  let r : Spacing := ⟨R.val/D.val,div_pos R.property D.property⟩
  have hr : r.val ≤ R.val := div_le_self R.property.le (one_le_pow₀ hb.le)
  have he' : (fun i => D.val • positions x i) = (fun i => Stress.Fixed.Construction.Mesh.Root.embed (y i)) :=
    funext fun i => funext fun j => congrFun he (i,j)
  have hy : Function.Injective y := by
    have hY := separated_smul hx (pow_pos (zero_lt_one.trans hb) d).ne'
    rw [he] at hY
    intro i j h
    apply hY
    funext k
    change (y i k : ℝ) = y j k
    rw [h]
  have hs := insertionMoment_scale v.system h (fun i => s.vector (I i)) (positions x) D r
  rw [he',show Dilation.mesh D r = R from Subtype.ext (mul_div_cancel₀ _ D.property.ne')] at hs
  rw [← neutral_power a M p w ha I hx d,he,neutral_lattice a M p w ha h I hy hR]
  exact hs.trans (moment_shrink v.system h (fun i => mem_eigen.mp (s.mode (I i)).1) hd hr)

include ha h in
theorem neutral_moment {R : Spacing} (hR : R.val+R.val ≤ 1) {x : Region q}
    (hx : x ∈ separated q)
    (hd : ∀ i j, i ≠ j → R.val+R.val < radius (positions x i - positions x j)) :
    g x = insertionMoment v.system h (fun i => s.vector (I i)) (positions x) R := by
  have hb : 1 < width m := by exact_mod_cast (one_lt_two.trans v.wide)
  let Y n := Smooth.Grid.snap (width m) n x
  let X n := Smooth.Grid.point (width m) n (Y n)
  have ht : Tendsto X atTop (𝓝 x) := Smooth.Grid.point_snap_tendsto hb x
  have hp (i) : Tendsto (fun n => positions (X n) i) atTop (𝓝 (positions x i)) :=
    ((Smooth.continuous_positions i).tendsto _).comp ht
  have hsep : ∀ᶠ n in atTop, ∀ i j, i ≠ j →
      R.val+R.val ≤ radius (positions (X n) i - positions (X n) j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact .of_forall fun _ h => (h hij).elim
    exact (((Collision.radius_continuous.tendsto _).comp ((hp i).sub (hp j))).eventually_const_le
      (hd i j hij)).mono fun _ h _ => h
  have hl := ((neutral_smooth a M p w ha I).continuousOn.continuousAt
    (Smooth.open_separated.mem_nhds hx)).tendsto.comp ht
  have hr := moment_tendsto v.system h (z := fun i => s.vector (I i))
    (fun i => mem_eigen.mp (s.mode (I i)).1) (y := fun n => positions (X n)) hp R
  refine tendsto_nhds_unique hl (hr.congr' ?_)
  filter_upwards [hsep,ht.eventually (Smooth.open_separated.mem_nhds hx)] with n h₁ h₂
  refine (neutral_mesh a M p w ha h I hR h₂ n (y := sites (Y n)) ?_ h₁).symm
  funext i
  change b^n * ((Y n i:ℝ) / b^n) = (Y n i:ℝ)
  exact mul_div_cancel₀ _ (pow_pos (Nat.cast_pos.mpr (width_pos m) : 0 < b) n).ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
