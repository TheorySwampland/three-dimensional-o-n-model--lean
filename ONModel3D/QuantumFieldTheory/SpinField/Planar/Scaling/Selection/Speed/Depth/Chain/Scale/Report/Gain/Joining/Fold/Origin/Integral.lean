module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Origin.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Ordered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Real.Letter

/-! The stationary integral sees the same marked exterior and the same reference axis as the finite window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin

open Critical Reference Finset Filter MeasureTheory
open Meet.Reading (Hilbert)
open Meet.Restart.Layer (shiftMap shiftMap_zero)
open Letter.Packet.Field (Model)
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic.Short (Cloud snap origin snap_origin region)
open Selection.Return.Local
open LocalTest (regular)
open Smooth (sites)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Lookup.Symmetry.Interval.Leg (entry)
open Chain.Scale.Report.Gain.Carrier.Contact (model_positive)
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Recovery.Letter
open scoped Classical Topology RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r q : ℕ} {v : Model Q Δ m (A × Tag.Bits)}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {ψ : Group3 →* Equiv.Perm A} (h : v.U.letter = bits ψ)
    (hp : 0 < entry v.system v.W 0 0)

local notation "b" => (width m:ℝ)
local notation "u" => (b^(3:ℝ) * (b^Δ)^q)

set_option maxHeartbeats 1200000

theorem integral (D : Seed.Stencil q) (j : ℕ) (X : regular v.fixed) :
    Response.letterIntegral v
      (Fin.cons X (fun i => (Seed.physical v h hp).test (D.c i)) :
        Fin (q+1) → regular v.fixed) (sites (snap m j (origin D.x))) =
      ⟪X.val,exterior (Seed.mark v) v.q j (D.order m j)⟫ := by
  rw [snap_origin,Response.letterIntegral,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Meet.Terminal.evaluate_word v.q (Lag.sites j (D.order m j))
    (Lag.product j (D.order m j) (Seed.mark v)),
    ae_all_iff.mpr fun i => Seed.shifted h hp (D.c i) (sites (snap m j D.x) i)] with ω hω he
  rw [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_zero,shiftMap_zero,Real.inner_apply]
  unfold exterior
  rw [hω,Function.comp_apply,Lag.product_restrict]
  have hh : (∏ i, (shiftMap v.fixed v.homogeneous (sites (snap m j D.x) i)
      ((Seed.physical v h hp).test (D.c i))).val ω) =
      ∏ i : Survey.Index (D.order m j), Seed.mark v ((D.order m j).get i).2.2
        (ω ((D.order m j).get i).1) := by
    refine Fintype.prod_equiv (Survey.place D j m) _ _ fun i => ?_
    rw [Survey.get]
    exact he i
  rw [← hh]
  rfl

theorem pair (d : Spacing) (j : ℕ) :
    Response.letterIntegral v (fun _ : Fin 2 => (Seed.physical v h hp).test 0)
      (sites (snap m j (d.val • Survey.line))) =
      Meet.Mixing.mean v.q (Lag.pairSites ⌊b^j*d.val⌋₊)
        (Lag.pairTest (Seed.mark v) ⌊b^j*d.val⌋₊) := by
  rw [Response.letterIntegral,Meet.Fisher.expand_mean (model_positive v)]
  let X := (Hilbert.tests v.q).expand (Lag.pairSites ⌊b^j*d.val⌋₊)
    (Lag.pairTest (Seed.mark v) ⌊b^j*d.val⌋₊)
  change _ = (Meet.Reading.Orbit.source v.fixed).law X
  rw [Meet.Restart.Layer.law_integral]
  apply integral_congr_ae
  filter_upwards [Meet.Terminal.evaluate_word v.q (Lag.pairSites ⌊b^j*d.val⌋₊)
    (Lag.pairTest (Seed.mark v) ⌊b^j*d.val⌋₊),Seed.shifted h hp 0 0,
    Seed.shifted h hp 0 (Survey.axis ⌊b^j*d.val⌋₊)] with ω hω h₁ h₂
  rw [Fin.prod_univ_two,Survey.first,Survey.second,h₁,h₂]
  exact hω.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin
end
