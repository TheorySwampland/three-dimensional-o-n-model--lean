module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Physical

/-! Keep the stronger source and the lower-priced graph
column together with the actual microscopic probe. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu

open Filter
open scoped Topology

open Critical Network Network.Flow
open Network.Flow.Slot (Mass Room Placement Local scale)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed nearest phase phase_mem)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Recovery.Layer.Match
open Letter.Period.Magnetic.Packing (Grid)
open Letter.Period.Magnetic.Placement (Layout)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u γ r : ℝ} {η : Wide} {h : Room F u η γ}
    {m j n : ℕ}

variable {A : Type} [Fintype A] {Δ σ : ℝ}

open Recovery.Letter (Word)
open Finset
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]

open Network.Eliminate (low)
open Calibration.High (Supply)
open Equator.Rigid (normalizedKernel)
open Mobius.Table (Clean state stretch)
open Mobius (Inner)
variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ] {Q : FieldLaw 2}
    {p d : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)

local notation "W" => Mass X.F u
local notation "L" => low Q Δ p


open Support (Space)
variable {θ : Wide} {ι : Type} {l : Filter ι} {M b k : ι → ℕ}
    (s : Signal A X.F u Δ σ) (q : Room X.F u θ (X.F.ratio.val^3))

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem lower_le {v : ℝ} (hv : v ≤ u) (hη : η.val ≤ θ.val) :
    ‖lower F r hv hη‖ ≤ 1 := by
  have hi : ‖Support.toSlot (F := F) (u := u) r‖ ≤ 1 := Letter.Period.Magnetic.N.norm_reindex_le _ _
  have hj : ‖Start.includeCell F r hv (Finset.Subset.refl {0})‖ ≤ 1 :=
    Start.includeCell_bound _ _
  have hk : ‖Start.drop F v r {0} hη‖ ≤ 1 := Start.drop_bound _
  unfold lower
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans hi)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hk).trans hj)

structure Column (hw : η.val ≤ θ.val) (r : ℝ) (m j n b k : ℕ) (C D : ℝ) where
  size : Size X.F r j n
  fits : ∀ a, Fits X.F u r m j n (X.F.ends.inner a)
  source : L →L[ℝ] Space X.F (r/2) r {0}
  bound : ‖source‖ ≤ C
  Y : Calibration.Gap.Menu A m (m-m/2) X.m.Q
  price : ∀ v, Y.J v = lower X.F r (size.allow X.h) hw (source v)
  probe : ∀ w, ‖Y.probe w‖ ≤ D
  test : ∀ (f : Word A m → ℝ) (O : Space X.F (r/2) r {0} →L[ℝ] ℝ),
    (∀ a, ∑ w, f w * s.weight r m j n b k (X.F.ends.inner a) w =
      O (clip (r/2) r (wordGraph q (X.F.ends.inner a) r m j n (s.vector j n b k)))) →
    ∀ x, ∑ w, f w * Y.probe w x = O (source x)

theorem Column.cost {hw : η.val ≤ θ.val} {b k : ℕ} {C D : ℝ}
    (z : Column X s q hw r m j n b k C D) :
    ‖z.Y.J‖ ≤ C := by
  have he : z.Y.J = (lower X.F r (z.size.allow X.h) hw).comp z.source :=
    ContinuousLinearMap.ext z.price
  rw [he]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg z.source) (lower_le (F := X.F) (r := r) (z.size.allow X.h) hw)).trans z.bound)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu
end
