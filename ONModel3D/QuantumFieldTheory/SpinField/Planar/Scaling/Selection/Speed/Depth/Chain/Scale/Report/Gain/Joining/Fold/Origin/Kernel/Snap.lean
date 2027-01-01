module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Origin.Kernel.Scale

/-! Convergence of the centered insertion on the actual floor grid at a separated exterior cloud. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin.Kernel

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup Outer)
open Letter.Period (StationaryCoordinates Neutral)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset Filter
open Selection.Return.Local
open LocalTest (regular)
open Band (Spectrum)
open Smooth (Label sites separated kernel batch)
open Product (indices groupedSeries joint)
open Letter.Period.Magnetic.Short (Scaled Cloud snap region origin snap_origin)
open Letter.Period.Magnetic.Short.Spin (Prepared label advances)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    (M : ℕ) (w : Neutral s) {q : ℕ} {α : ℝ} {V : Spectrum s 3}
    {p : Letter.Period.Magnetic.Short.Spin.Seed v} {t : MvPowerSeries (Fin r) ℝ}
    {x : Cloud q}

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "b" => (width m:ℝ)
local notation "ρ" => residue a.drift M a.experiment.zero
local notation "u" => (b^(3:ℝ) * (b^Δ)^q)

set_option maxHeartbeats 1200000

variable {he : Outer v} {z : Level s he 3} (π : Projection z)

theorem snapped (h : Prepared a V p t α) (hx : Function.Injective (origin x))
    (j : Fin r) (c : Fin q → Fin 2) :
    Tendsto (fun n => u^n * ρ (joint a M (Fin.cons (w.centered j) (batch (label V p ∘ c) 0) :
      Fin (q+1) → Test) (sites (snap m n (origin x))))) atTop
      (𝓝 (ρ (kernel a M (Fin.cons (Smooth.neutral π w j) (label V p ∘ c)) (region (origin x))))) := by
  let y := region (origin x)
  have hy : y ∈ separated (q+1) := hx
  obtain ⟨K,hK,hm,hs⟩ := exists_compact_between (isCompact_singleton (x := y))
    Smooth.open_separated (Set.singleton_subset_iff.mpr hy)
  have hi : y ∈ interior K := hm (Set.mem_singleton _)
  have hw : 1 < width m := by exact_mod_cast Smooth.base_one v
  have ht := Smooth.Grid.point_snap_tendsto hw y
  let L := (ρ).toLinearMap
  have hc := (Smooth.kernel_smooth a M h.available
    (Fin.cons (Smooth.neutral π w j) (label V p ∘ c)) L).continuousOn.continuousAt
    (Smooth.open_separated.mem_nhds hy)
  obtain ⟨ε,hε,h₁⟩ := Response.insertion_compact a M π w h.available (label V p ∘ c) j L hK hs
  refine (hc.tendsto.comp ht).congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hε)
  filter_upwards [h₁,ht.eventually (mem_interior_iff_mem_nhds.mp hi)] with n hn hg
  rw [Real.dist_eq,abs_sub_comm,← scale M w h j c n x]
  exact hn _ hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin.Kernel
end
