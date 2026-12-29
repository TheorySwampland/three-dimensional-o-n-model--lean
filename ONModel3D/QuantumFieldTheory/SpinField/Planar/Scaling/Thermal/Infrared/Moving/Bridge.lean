module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Nest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Unit
import Mathlib.Tactic.Ring

/-! The same row is observed at two radii. A finite family of annular
readings is eventually bounded by the radial norm of each exterior test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving

open Filter
open scoped Topology InnerProductSpace

open Critical Critical.Interaction MeasureTheory QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress (magneticExtension)
open Stress.Insertion.Radial (flow)
open Stress.Multiple.Expansion.Window (width)
open Planar.Recovery.Layer.Match.Sphere (rev)

variable {S : LatticeFamily} {b : ℕ → Length.Band} {a z : ℕ → Spacing} {Δ : ℝ}
  {L : ℕ → Infrared.Row} {G : ℝ → ℝ} {H : Dipole} {r u w : ℕ → ℝ}
  {Y : FieldLaw 2} {K : Kernel 2} {μ : FieldLaw 2}

open Correlation (tick tick_unit tick_add)

def annular (hS : IsRawField S) (Δ : ℝ) (a z : ℕ → Spacing) (j i : ℕ)
    (X : Cell annulus) : Observable :=
  sample hS (scaledMesh (beat j) (a i)) (scaledUnit Δ (beat j) (z i)) X.row

theorem beat_shift (j k : ℕ) : width (width (beat k) small) (beat j) = beat (j+4+k) := by
  apply Subtype.ext
  change tick k * (1/16) * tick j = tick (j+4+k)
  rw [tick_add,tick_add,show tick 4 = 1/16 by norm_num [tick]]
  ring

theorem annular_eq (hS : IsRawField S) (Δ : ℝ) (a z : ℕ → Spacing)
    (j k i : ℕ) (X : Cell annulus) :
    annular hS Δ a z (j+4+k) i X = sample hS (scaledMesh (beat j) (a i))
      (scaledUnit Δ (beat j) (z i)) (X.row.shrink Δ (width (beat k) small)) := by
  rw [sample_twice hS Δ _ _ _ _ (show X.row.compact from fun p => (X.inside p).1),beat_shift]
  rfl

theorem annular_limit (hS : IsRawField S) (h : Reheat.Realization S b a z Y)
    (hs : Scales Y Δ) (g : Chart (unitLaw Y) K Δ) (j k : ℕ) (X : Cell annulus) (A : Test) :
    Tendsto (fun i => linearPair (XY.freeState (b i)) (annular hS Δ a z (j+4+k) i X)
        (pulse hS Δ a z j i A)) atTop
      (𝓝 ⟪g.middle X,flow (magneticExtension K) Δ (tick k) (g.image A)⟫_ℝ) := by
  induction A using Finsupp.induction_linear with
  | zero =>
    simp only [map_zero,inner_zero_right]
    exact tendsto_const_nhds
  | add A B ha hb =>
    simp only [map_add,inner_add_right]
    exact ha.add hb
  | single A c =>
    rw [g.image_atom,map_smul,real_inner_smul_right]
    have ht := sample_limit (scale h hS hs (beat j)) hS
      (X.shrink_bound Δ (width (beat k) small)) A.apply_bound
    have he := g.bridge X A (beat k) (beat_le k)
    change Planar.Recovery.Layer.Match.Sphere.Row.pair _ _ _ =
      ⟪g.middle X,flow (magneticExtension K) Δ (tick k) (g.outer A)⟫_ℝ at he
    rw [← he]
    refine (ht.const_mul c).congr fun i => ?_
    rw [annular_eq,pulse,observe_atom,map_smul]
    rfl

theorem annular_bound (hS : IsRawField S) (h : Reheat.Realization S b a z Y)
    (hs : Scales Y Δ) (g : Chart (unitLaw Y) K Δ) (j k : ℕ)
    {N : ℕ} (X : Fin N → Cell annulus) (A : Test) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ n,
      |Infrared.pairing (XY.freeState (b i)) (annular hS Δ a z (j+4+k) i (X n))
        (pulse hS Δ a z j i A)| ≤ ‖flow (magneticExtension K) Δ (tick k) (g.image A)‖ + ε := by
  apply eventually_all.mpr
  intro n
  let y := flow (magneticExtension K) Δ (tick k) (g.image A)
  have hu : |⟪g.middle (X n),y⟫_ℝ| ≤ ‖y‖ :=
    (abs_real_inner_le_norm ..).trans (mul_le_of_le_one_left (norm_nonneg _) (g.middle_norm _))
  exact (annular_limit hS h hs g j k (X n) A).abs.eventually_le_const (hu.trans_lt (lt_add_of_pos_right _ he))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving
end
