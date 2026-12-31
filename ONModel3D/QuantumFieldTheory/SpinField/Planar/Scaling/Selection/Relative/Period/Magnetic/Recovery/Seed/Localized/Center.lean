module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Dilation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The centered insertion functional tested against any separated exterior word converges on the rounded grid. The same limit holds after the stationary velocity contracts the neutral slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap unitTest)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet)
open Module MvPowerSeries Finset Filter
open LocalTest (regular blend)
open Selection.Return.Local
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous

open Selection.Return.Local.Response (Moves weigh lower)
open Selection.Return.Local.Pair (jetRead)
open Band (Spectrum)

variable (w : Neutral s) {n N : ℕ}
    (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (u : Fin r → Jet ℂ n)


open Letter.Period.Magnetic.Short (Cloud region origin snap)
open Product (joint)
open Smooth (Available Label batch sites kernel)
open Selection.Return.Local.Response (Settles)
open Letter.Packet.Field.Low (Outer)
local notation "b" => (width m : ℝ)
variable {a M} {q : ℕ} {V : Spectrum s 3} {x : Cloud q}
    {he : Outer v} {z : Level s he 3} (p : Projection z)

variable (a M)


theorem insertion_settles (ha : Available s) (P : Fin q → Label s) (j : Fin r)
    (hx : Function.Injective (origin x)) :
    Settles (fun d => Product.joint a M
      (Fin.cons (Smooth.insertionInput w d j) (batch P d) : Fin (q+1) → Test)
      (sites (snap m d (origin x))))
      (kernel a M (Fin.cons (Smooth.neutral p w j) P) (region (origin x))) := by
  intro L
  let X := region (origin x)
  have hz : X ∈ Smooth.separated (q+1) := hx
  obtain ⟨K,hK,hm,hs⟩ := exists_compact_between (isCompact_singleton (x := X))
    Smooth.open_separated (Set.singleton_subset_iff.mpr hz)
  have hi : X ∈ interior K := hm (Set.mem_singleton _)
  have hw : 1 < width m := by exact_mod_cast Smooth.base_one v
  have ht := Smooth.Grid.point_snap_tendsto hw X
  obtain ⟨ε,hε,hb⟩ := Response.insertion_compact a M p w ha P j L hK hs
  have hk := ((Smooth.kernel_smooth a M ha (Fin.cons (Smooth.neutral p w j) P) L).continuousOn.continuousAt (Smooth.open_separated.mem_nhds hz)).tendsto.comp ht
  let D (d : ℕ) := L (Product.joint a M
    (Fin.cons (Smooth.insertionInput w d j) (batch P d) : Fin (q+1) → Test)
      (sites (snap m d (origin x)))) -
    L (kernel a M (Fin.cons (Smooth.neutral p w j) P)
      (Smooth.Grid.point (width m) d (snap m d (origin x))))
  have hD : Tendsto D atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hε)
    filter_upwards [hb,ht.eventually (mem_interior_iff_mem_nhds.mp hi)] with d hd hx'
    rw [Real.norm_eq_abs]
    exact hd _ hx'
  have hv := hD.add hk
  rw [zero_add] at hv
  refine hv.congr fun d => ?_
  exact sub_add_cancel _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
