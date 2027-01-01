module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Average
public import Mathlib.Algebra.Module.Projective

/-! Keep this single choice of finite tables on the parameter arc.
At the center their readings are already exactly normalized. -/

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

open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Carrier.Balance (FixedOn fixed_expand)
open Carrier.Spin (carryWord)
open Spectrum (Base Admitted)
open Packet.Scene (word expand_word)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m n N : ℕ} {q : Letters A} {L : Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {x : Base β L q} {V : Hilbert q}

open Equator.Rigid (normalizedLaw normalizedKernel)
open Letter.Packet.Field.Annulus.Symmetry (fixed)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Joining.Lifting.Lattice (base)
open Stress.Shear.Positive (vacuum)

structure Panel (β : Group3 →* Equiv.Perm A) (F : Type)
    [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ) where
  value : F →ₗ[ℝ] (Word A n → ℝ)
  invariant : ∀ z, Invariant β (value z)

namespace Panel

variable (w : Panel β F N)

def seed (x : Base β L q) : F →ₗ[ℝ] Hilbert q :=
  (centered x N).comp w.value

theorem fixedOn (x : Base β L q) (z : F) :
    FixedOn x.strict N (w.seed x z) := centered_fixed x _

theorem admitted (x : Base β L q) (z : F) :
    Admitted x (w.seed x z) := centered_admitted x (w.invariant z)

theorem seed_eq (x : Base β L q) (z : F) :
    w.seed x z = Passage.centered q N (w.value z) := centered_eq x _

end Panel

private theorem panel_of_surjection (x : Base β L q)
    (D : Hilbert q →ₗ[ℝ] F) (T : (Word A N → ℝ) →ₗ[ℝ] F)
    (hD : D (Hilbert.tests q).one = 0)
    (hT : ∀ g, T g = D ((Hilbert.tests q).expand (box N) g))
    (ha : ∀ g, T (symmetrize x N g) = T g)
    (hs : Function.Surjective T) :
    ∃ w : Panel β F N, ∀ z, D (w.seed x z) = z := by
  obtain ⟨R,hR⟩ := T.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  let w : Panel β F N :=
    ⟨(symmetrize x N).comp R,fun z => symmetrize_invariant x (R z)⟩
  refine ⟨w,fun z => ?_⟩
  rw [Panel.seed,LinearMap.comp_apply,centered_apply]
  unfold Joining.Projection.fluctuation
  rw [map_sub,map_smul,hD,smul_zero,sub_zero,← hT]
  exact (ha (R z)).trans (DFunLike.congr_fun hR z)

variable [Nonempty A] [FiniteDimensional ℝ F] {G : Reference.Source} {v : Letter.Packet.Field.Model Q Δ m A}
    {E : Submodule ℝ (space Q Δ)} [FiniteDimensional ℝ E]
    (hg : Reference.Generates G (normalizedLaw Q)) (h : Sector E 3) (e : E ≃ₗ[ℝ] F)
    (hf : E ≤ Selection.Letter.Packet.Field.Annulus.Symmetry.fixed v.system v.orthogonal)

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 4096 in
omit [FiniteDimensional ℝ F] in
include hf in
theorem panel (hi : Selection.Letter.Packet.Field.Low.Inner v)
    (hz : vacuum (normalizedKernel Q) Δ ∈ Eᗮ) :
    ∃ N, ∃ w : Panel v.U.letter F N, ∀ z,
      read (actual v) (physical v) hg h e N (w.seed (base v) z) = z := by
  obtain ⟨N,hN⟩ := reach hg h e hi
  exact ⟨N,panel_of_surjection (q := v.q) (β := v.U.letter) (N := N) (base v)
    (read (actual v) (physical v) hg h e N) (table (actual v) (physical v) hg h e N)
    (read_one (actual v) (physical v) hg h e hz N)
    (table_apply (n := N) (actual v) (physical v) hg h e)
    (average_table (n := N) hg h e hf) hN⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate
end
