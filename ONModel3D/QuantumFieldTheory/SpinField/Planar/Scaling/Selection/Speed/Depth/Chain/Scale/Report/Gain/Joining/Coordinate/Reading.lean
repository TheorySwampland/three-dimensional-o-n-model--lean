module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Cylinder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compensate the magnetic readout for the chosen support radius.
The result only depends on the cylinder. A zero readout means that
its full low projection vanishes as soon as that projection lies in
the selected sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate

open Filter Finset MeasureTheory Critical Stress Reference
open Critical.Interaction (Kernel)
open Spherical (Data Hall)
open Network.Flow (radial)
open Stress.Insertion.Radial (Band UnitRadius flow flow_mul flow_symm band_lower)
open Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open scoped Classical Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ p B b t : ℝ}
    {W : Submodule ℝ (Hall K Δ)}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

open Letter.Packet.Field (Model mean mean_norm mean_refine)
open Letter.Packet.Field.Model (ball)
open Letter.Packet.Field.Annulus (Local)
open Spherical (Inner inward)
open Packet (Scene)
open Packet.Scene (word expand_word)
open Carrier.Balance (FixedOn)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (project)
open Critical.Cut (box_subset)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m n N : ℕ} {q : Letters A} {L : Reference.Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {x : Spectrum.Base β L q} {κ : ℝ} {R : Spacing}
    {G : Reference.Source} {V : Hilbert q}
    (v : Scene x R κ) (s : Data v.μ K v.Δ) (hg : Reference.Generates G v.μ)

variable {E : Submodule ℝ (Hall K v.Δ)} [FiniteDimensional ℝ E]
    (h : Sector E p) (e : E ≃ₗ[ℝ] F) {C : ℝ}

theorem radius_one (n : ℕ) : 1 < (ball n).val := by
  change (1:ℝ) < 2*(n+1:ℝ)
  linarith only [Nat.cast_nonneg (α := ℝ) n]

theorem radius_mono (hn : n ≤ N) : (ball n).val ≤ (ball N).val := by
  change 2*(n+1:ℝ) ≤ 2*(N+1:ℝ)
  linarith only [show (n:ℝ) ≤ N from Nat.cast_le.mpr hn]

def read (n : ℕ) : Hilbert q →ₗ[ℝ] F :=
  e.toLinearMap.comp ((h.undo s (radius_one n)).comp (column v s hg n))

theorem read_apply (n : ℕ) (V : Hilbert q) :
    read v s hg h e n V = e (h.undo s (radius_one n) (column v s hg n V)) := rfl

theorem read_zero (n : ℕ) (V : Hilbert q) :
    read v s hg h e n V = 0 ↔ column v s hg n V ∈ Eᗮ := by
  rw [read_apply,← h.undo_zero s (radius_one n)]
  exact e.map_eq_zero_iff

theorem same_read {X Y : Field 2 → ℝ} {r : Spacing}
    (hX : Local r X) (hY : Local r Y) (he : X = Y) :
    Spherical.Heat.read s hg hX = Spherical.Heat.read s hg hY := by
  subst Y
  rfl

theorem read_consistent (hn : n ≤ N) (hv : FixedOn x.strict n V) :
    read v s hg h e N V = read v s hg h e n V := by
  let u : Spacing := ⟨(ball n).val / (ball N).val,div_pos (ball n).property (ball N).property⟩
  have hu : UnitRadius u.val :=
    ⟨u.property,(div_le_one (ball N).property).mpr (radius_mono hn)⟩
  have hr : (ball n).val = (ball N).val*u.val :=
    (mul_div_cancel₀ _ (ball N).property.ne').symm
  have hx := v.cylinder (word x n V)
  have hy := same_read v s hg (v.cylinder (word x N V)) (hx.enlarge (radius_mono hn))
    (same_mean v hv hn).symm
  rw [read_apply,read_apply,column_apply,column_apply,hy,Spherical.Heat.enlarge s hg hx hr hu.2,
    h.undo_enlarge s (radius_one n) (radius_one N) hu hr]

theorem read_bound (hC : 0 ≤ C) (he : ∀ w, ‖e w‖ ≤ C*‖w‖)
    {a : ℕ} (hp : p ≤ a) (hv : FixedOn x.strict n V) :
    ‖read v s hg h e n V‖ ≤ C*2^a*(1+(n:ℝ))^a*‖V‖ := by
  have hr := Real.rpow_le_rpow_of_exponent_le (radius_one n).le hp
  rw [Real.rpow_natCast] at hr
  rw [read_apply]
  refine (he _).trans ?_
  refine (mul_le_mul_of_nonneg_left ((h.undo_bound s (radius_one n) _).trans
    (mul_le_mul hr (column_norm v s hg hv) (norm_nonneg _) (pow_nonneg (ball n).property.le _))) hC).trans_eq ?_
  change C*((2*((n:ℝ)+1))^a*‖V‖) = _
  rw [add_comm (n:ℝ),mul_pow]
  ring

theorem read_high {j : ℝ} [FiniteDimensional ℝ (Band (magneticExtension K) v.Δ j)]
    (hs : (Band (magneticExtension K) v.Δ j).starProjection (column v s hg n V) ∈ E)
    (hz : read v s hg h e n V = 0) : Spherical.Heat.High s hg (v.cylinder (word x n V)) j := by
  let U := Band (magneticExtension K) v.Δ j
  let Z := column v s hg n V
  have ht := (Submodule.mem_orthogonal _ _).mp ((read_zero v s hg h e n V).mp hz) _ hs
  have hu : U.starProjection Z = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [← U.inner_starProjection_left_eq_right,U.starProjection_eq_self_iff.mpr
      (show U.starProjection Z ∈ U from (U.orthogonalProjectionOnto Z).property)]
    exact ht
  exact U.starProjection_apply_eq_zero_iff.mp hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate
end
