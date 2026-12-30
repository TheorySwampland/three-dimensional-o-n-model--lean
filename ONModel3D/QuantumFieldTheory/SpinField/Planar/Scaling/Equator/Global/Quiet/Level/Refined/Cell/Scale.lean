module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Envelope
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Table.Turn
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! Relative exactness involves only bounded open windows and the
commutant of their joins. Thus bounded-window covariance is sufficient
to test it on the orbit of radius one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cell

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {A B E F : Set ℂ} {z : ℂ} {r : ℝ}
    {ι : Type*}

open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Loop.Time Filter
open Physical (thickness hull core Nested)

variable {G : Ground H} {τ : ℕ → ℝ} {V : Filter Light.Index} {κ s : ℝ}

open UniqueCFT.Entropy.Sweep (PlanarMap magnify)
open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_commutant conjugate_inv)
open scoped Pointwise

variable {Ω : H}

private theorem inj (U : Motion H) : Function.Injective (conjugate U) :=
  Function.LeftInverse.injective (conjugate_inv U)

theorem interior_scaled (hs : 0 < s) (hm : PlanarMap Ω M M (fun z => s • z))
    (ha : IsOpen A) (hb : Bornology.IsBounded A) (he : IsOpen E) (hd : Bornology.IsBounded E) :
    InteriorExact (placed M s) A E ↔ InteriorExact M A E := by
  obtain ⟨U,_,hu⟩ := Table.conjugates hs hm
  rw [InteriorExact,InteriorExact,hu A ha hb,hu E he hd,
    hu _ (ha.sdiff isClosed_closure) (hb.subset sdiff_subset),truncateRail_eq,truncateRail_eq,
    conjugate_commutant,← conjugate_join,conjugate_commutant,(inj U).eq_iff]

theorem exterior_scaled (hs : 0 < s) (hm : PlanarMap Ω M M (fun z => s • z))
    (ha : IsOpen A) (hb : Bornology.IsBounded A) (he : IsOpen E) (hd : Bornology.IsBounded E) :
    ExteriorExact (placed M s) A E ↔ ExteriorExact M A E := by
  obtain ⟨U,_,hu⟩ := Table.conjugates hs hm
  rw [ExteriorExact,ExteriorExact,hu A ha hb,hu E he hd,
    hu _ (ha.sdiff isClosed_closure) (hb.subset sdiff_subset),conjugate_commutant,
    conjugate_commutant,← conjugate_join,(inj U).eq_iff]

theorem interior_disks {r R : ℝ} (hs : 0 < s) (hr : 0 < r) :
    InteriorExact (placed M s) (ball 0 R) (ball 0 r) ↔
      InteriorExact M (ball 0 (s*R)) (ball 0 (s*r)) := by
  unfold InteriorExact placed
  change truncateRail (M (s • ball (0:ℂ) R)) (M (s • ball (0:ℂ) r)) =
    M (s • (ball (0:ℂ) R \ closure (ball (0:ℂ) r))) ↔ _
  rw [closure_ball _ hr.ne',closure_ball _ (mul_pos hs hr).ne',smul_set_sdiff₀ hs.ne',
    smul_ball hs.ne',smul_ball hs.ne',smul_closedBall' hs.ne',smul_zero,Real.norm_of_nonneg hs.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cell
