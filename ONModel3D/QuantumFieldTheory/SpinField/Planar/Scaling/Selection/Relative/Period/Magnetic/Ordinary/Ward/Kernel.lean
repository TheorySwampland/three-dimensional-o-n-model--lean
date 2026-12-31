module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Ordinary.Ward.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Ordinary.Ward.Kelvin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Real.Covariance

/-! At separated real positions the residue equals the physical
mixed moment on every sufficiently small common sphere. On a
lattice approximant use its magnified radius before pulling back. -/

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
open Response (siteRow separated_smul magnification invertedRow inverted_separated
  positions_inverted exists_openings)
open scoped Classical Topology ContDiff

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r q : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ) (ha : Available s) (h : Vertex.Joint Q)
    {P : Fin q → Label s} {z : Fin q → space Q Δ} (hz : ∀ i, Scalar (P i) (z i))

local notation "b" => (width m:ℝ)
local notation "g" => fun x => residue a.drift M a.experiment.zero (kernel a M P x)

include ha in
theorem smooth (P : Fin q → Label s) :
    ContDiffOn ℝ ∞ (fun x => residue a.drift M a.experiment.zero (kernel a M P x)) (separated q) :=
  Smooth.kernel_smooth a M ha P (residue a.drift M a.experiment.zero).toLinearMap

include ha h hz

private theorem mesh {R : Spacing} {x : Region q} (hx : x ∈ separated q) (n : ℕ)
    {y : Fin q → Site} (he : (b^n) • x = siteRow y)
    (hd : ∀ i j, i ≠ j → R.val+R.val ≤ radius (positions x i - positions x j)) :
    (g) x = moment v.system h (fun i => (P i).energy) z (positions x) R := by
  let D := magnification m n
  have he' : (fun i => D.val • positions x i) = (fun i => embed (y i)) :=
    funext fun i => funext fun j => congrFun he (i,j)
  have hy : Function.Injective y := by
    have hY := separated_smul hx D.property.ne'
    change (b^n) • x ∈ separated q at hY
    rw [he] at hY
    intro i j h
    apply hY
    funext k
    change (y i k : ℝ) = y j k
    rw [h]
  have hg (i j) (hij : i ≠ j) : (Dilation.mesh D R).val + (Dilation.mesh D R).val ≤
      radius (embed (y i) - embed (y j)) := by
    change D.val * R.val + D.val * R.val ≤ _
    rw [← congrFun he' i,← congrFun he' j,← smul_sub,Stress.Geometry.radius_smul D.property.le,
      ← mul_add]
    exact mul_le_mul_of_nonneg_left (hd i j hij) D.property.le
  have hs := moment_scale v.system h (fun i => (P i).energy) z (positions x) D R
  rw [he'] at hs
  dsimp only
  rw [← power a M ha P hx n,he,identified a M ha h (fun i => (hz i).toRepresents)
    (fun i => (hz i).nonneg) hy hg]
  exact hs

theorem realization {R : Spacing} {x : Region q} (hx : x ∈ separated q)
    (hd : ∀ i j, i ≠ j → R.val+R.val < radius (positions x i - positions x j)) :
    (g) x = moment v.system h (fun i => (P i).energy) z (positions x) R := by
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
  have hl := ((smooth a M ha P).continuousOn.continuousAt
    (Smooth.open_separated.mem_nhds hx)).tendsto.comp ht
  have hr := moment_tendsto h hz (y := fun n => positions (X n)) hp R
  refine tendsto_nhds_unique hl (hr.congr' ?_)
  filter_upwards [hsep,ht.eventually (Smooth.open_separated.mem_nhds hx)] with n h₁ h₂
  refine (mesh a M ha h hz h₂ n (y := sites (Y n)) ?_ h₁).symm
  funext i
  change b^n * ((Y n i:ℝ) / b^n) = (Y n i:ℝ)
  exact mul_div_cancel₀ _ (pow_pos (Nat.cast_pos.mpr (width_pos m) : 0 < b) n).ne'

theorem small_moment {x : Region q} (hx : x ∈ separated q) :
    ∃ ε > (0:ℝ), ∀ R : Spacing, R.val < ε →
      (g) x = moment v.system h (fun i => (P i).energy) z (positions x) R := by
  have h₁ : ∀ᶠ d in 𝓝 (0:ℝ), ∀ i j, i ≠ j → d < radius (positions x i - positions x j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact .of_forall fun _ he => (he hij).elim
    have hx' : Function.Injective (positions x) := hx
    exact (eventually_lt_nhds (Stress.Geometry.radius_pos (sub_ne_zero.mpr (hx'.ne hij)))).mono
      fun _ h _ => h
  have h₂ := (h₁.and (eventually_lt_nhds zero_lt_one)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  obtain ⟨d,⟨hd,h₃⟩,hpos⟩ := (h₂.and self_mem_nhdsWithin).exists
  refine ⟨d/2,half_pos hpos,fun R hR => ?_⟩
  have hlt : R.val+R.val < d := by linarith
  exact realization a M ha h hz hx
    fun i j h => hlt.trans (hd i j h)

theorem scale {x : Region q} (hx : x ∈ separated q) {t : ℝ} (ht : 0 < t) :
    t^totalEnergy P * (g) (t • x) = (g) x := by
  obtain ⟨ε,hε,h₁⟩ := small_moment a M ha h hz hx
  obtain ⟨δ,hδ,h₂⟩ := small_moment a M ha h hz (separated_smul hx ht.ne')
  let T : Spacing := ⟨t,ht⟩
  let R : Spacing := ⟨min ε (δ/t)/2,half_pos (lt_min hε (div_pos hδ ht))⟩
  have hR : R.val < min ε (δ/t) := half_lt_self (lt_min hε (div_pos hδ ht))
  have hS : (Dilation.mesh T R).val < δ := (lt_div_iff₀' ht).mp (lt_min_iff.mp hR).2
  rw [h₁ R (lt_min_iff.mp hR).1,h₂ (Dilation.mesh T R) hS]
  exact moment_scale v.system h (fun i => (P i).energy) z (positions x) T R

theorem invert {x : Region q} (hx : x ∈ separated q) (h₀ : ∀ i, positions x i ≠ 0) :
    (g) (invertedRow x) = (∏ i, radius (positions x i)^(2*(P i).energy)) * (g) x := by
  obtain ⟨ε,hε,h₁⟩ := small_moment a M ha h hz hx
  obtain ⟨δ,hδ,h₂⟩ := small_moment a M ha h hz (inverted_separated hx)
  obtain ⟨R,hR,hu,hu'⟩ := exists_openings (x := positions x) hx h₀ (lt_min hε hδ)
  rw [h₁ R (lt_min_iff.mp hR).1,h₂ R (lt_min_iff.mp hR).2,positions_inverted]
  exact inversion_moment h hz h₀ hu hu'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Ordinary.Ward
end
