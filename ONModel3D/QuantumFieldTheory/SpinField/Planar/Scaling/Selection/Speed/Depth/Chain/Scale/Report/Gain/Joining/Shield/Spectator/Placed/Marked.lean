module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Encode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Ungraded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply

/-! Read a compact polynomial on a separated marked tuple. The only extra scalar is the multiplicative compensation for its own marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed

open Critical Network Network.Flow MeasureTheory Finset
open Precision
open Equator.Rigid (normalizedKernel normalizedLaw)
open Network.Eliminate (low)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Initial (Good Polynomial)
open Letter.Period.Magnetic.Initial.Place (Valid)
open Letter.Period.Magnetic.Initial.Window (encoded integrate block)
open Network.Flow.Slot (Local Mass price price_pos)
open QFTInfra.Foundation (Point Config)
open scoped Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p₀ d u v r : ℝ} [FiniteDimensional ℝ (low Q Δ p₀)]
    {η : Wide} {X : Calibration.High.Supply κ Q Δ p₀ d u η}
    {b : Mark.Book κ} (he : X.F.ends = b.ends)
    (hv : v < 1/2) (θ : Wide)
    (g : Letter.Period.Magnetic.Initial.Layout X.F v r)
    (p : Polynomial r)
local notation "K" => normalizedKernel Q

include he in
theorem join_marked (x : Config 2 p.n) (hx : Good r x) (w : Slot.Local X.F v)
    (ha : ApartFrom X.F (g.diagram p.color x).val w.val) :
    Visit.test θ X.o g.protect hv (g.diagram p.color x).val (Slot.point θ w) =
      (∏ i, (g.unitAt x i).val^Δ) *
        (X.m.a ^ Flow.count w.val.2 * Mobius.Table.value K
        (Free.reading Q Δ X.k X.F.ratio.val (Free.data w.val) * Mobius.Table.monic p.color x)) := by
  have hp : Flow.Plain (g.diagram p.color x).val := by
    rw [g.diagram_val _ hx]; exact fun _ => rfl
  have hz : Flow.count (g.diagram p.color x).val.2 = 0 :=
    sum_eq_zero fun i _ => hp i
  have hh := (g.diagram p.color x).property
  have hl := Legal.join hh.1 w.property.1 (fun i j => Or.inl (ha i j))
  have hr := ha.reading X.valid.fit he X.valid.prints X.valid.linear.dual
    X.valid.geometry.conformal ⟨hh.1,hh.2.1⟩ ⟨w.property.1,w.property.2.1⟩ hp
  rw [Visit.test,Slot.pairing_point,X.F.put_slice,X.stable θ,Calibration.High.weight,
    Flow.reference_eq hl,Flow.count_join,hz,zero_add,hr,g.diagram_val _ hx,Probe.encode,
    mul_smul_comm,map_smul,smul_eq_mul,mul_left_comm]

include he in
theorem marked {D : Set Item} (hw : Letter.Period.Magnetic.Initial.Admissible X.F θ Δ)
    (hs : In g p D) {n : ℕ} {s : ℝ} (L : Layout X.F s v n)
    (hl : Avoid L D) (x : Fin n → Slot.Local X.F s) :
    outer g.protect hv θ X.o (p.mass g hw) (Slot.point θ (L.assemble x)) =
      X.m.a ^ Flow.count (L.assemble x).val.2 * integrate (Letter.Period.Magnetic.Initial.Window.block p) (fun t =>
        Mobius.Table.value K (Free.reading Q Δ X.k X.F.ratio.val
          (Free.data (L.assemble x).val) * t)) := by
  rw [outer_eq]
  let z := (L.assemble x).val
  let T := Free.reading Q Δ X.k X.F.ratio.val (Free.data z)
  let α := X.m.a ^ Flow.count z.2
  refine (Probe.evaluate θ g p hw _ (fun t => α * Mobius.Table.value K (T*t)) ?_).trans ?_
  · intro y hy hn
    rw [atom]
    have hh := (g.diagram p.color y).property
    exact join_marked he hv θ g p y hy _
      ((hl.far ⟨hh.1,hh.2.1⟩ (hs y hy hn)).apart x)
  simp only [integrate,Letter.Period.Magnetic.Initial.Window.density,
    mul_assoc,integral_const_mul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed
end
