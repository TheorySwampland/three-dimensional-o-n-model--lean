module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin.Graph

/-! The compressed original spectator acts on the same printed chart. A plain input leaves exactly the old marked compensation and its mixed polynomial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin

open MeasureTheory Network Network.Flow Critical Finset
open QFTInfra.Foundation (Point Config)
open Reference (Reader)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Recovery.Letter.Restart (wide)
open Scaling.Selection.Letter.Period.Magnetic.Placement (Layout shift)
open Scaling.Selection.Letter.Period.Magnetic.Initial.Place (Valid Invariant act)
open Scaling.Selection.Letter.Period.Magnetic.Initial.Window (encoded)
open Mark.Tree (nodes nodes_join nodes_scale mem_nodes)
open Slot (Mass Local shrinkBy)
open Placed (Avoid ApartFrom Span Far)
open Precision
open scoped Classical
variable {κ : Type} {F : Frame κ} {u v s : ℝ} {ℓ N n : ℕ}
    {V : Finset Site} {L : Layout F u v n} {z w : Flow.Family}
    {θ : Wide} {o : F.Tables}
local notation "a₀" => Recovery.Letter.Bump.mesh N
open Network.Eliminate (low)
open Equator.Rigid (normalizedKernel normalizedLaw)
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p₀ d : ℝ} [FiniteDimensional ℝ (low Q Δ p₀)]
    {η : Wide} {X : Calibration.High.Supply κ Q Δ p₀ d u η}
    {b : Mark.Book κ} (he : X.F.ends = b.ends)
    (hv : v < 1/2) (hi : Invariant X.F (Flow.value X.F.cost X.F.period_pos X.o θ.width))
    (hp : ∃ j : ℤ, (Recovery.Letter.Bump.mesh N).val = X.F.period^j)
    (hw : Valid X.F w) (hs : Shields X.F s V w)
local notation "R₀" => Visit.test θ X.o X.valid.fit.one hv (Slot.shrinkBy (a₀) w)

include hs in
theorem keeps (hl : Slot.ValidLocal X.F v (shrinkBy (a₀) w)) :
    Placed.Keeps X.valid.fit.one hv θ X.o (perimeter X.F N s V) R₀ :=
  fun _ _ h => h ⟨_,hl⟩ (compressed hs)

include he hi hp hw hs in
theorem prints :
    Prints θ R₀ (perimeter X.F N s V) Δ N
      (markedValue Q Δ X.k X.F.ratio.val (Free.data w) (X.m.a^Flow.count w.2)) := by
  intro q n L hL x hx
  let z := (L.assemble x).val
  have hz : Valid X.F z := ⟨(L.assemble x).property.1,(L.assemble x).property.2.1⟩
  have ha := (hL.far (valid_scale hp hw) (compressed hs)).apart x
  have ha' := restored ha
  have hv' := valid_scale (invert_period hp) hz
  have hp' := Mark.plain_scale (wide N) hx
  have ht : Flow.count (shrinkBy (wide N) z).2 = 0 :=
    sum_eq_zero fun i _ => hp' i
  have hl := Legal.join hv'.1 hw.1 (fun i j => Or.inl (ha' i j))
  have hr := ha'.reading X.valid.fit he X.valid.prints X.valid.linear.dual
    X.valid.geometry.conformal hv' hw hp'
  rw [Visit.test,Slot.pairing_point,X.F.put_slice,graph_read hi hp hw hz ha,
    X.stable θ,Calibration.High.weight,Flow.reference_eq hl,Flow.count_join,ht,zero_add,hr]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin
end
