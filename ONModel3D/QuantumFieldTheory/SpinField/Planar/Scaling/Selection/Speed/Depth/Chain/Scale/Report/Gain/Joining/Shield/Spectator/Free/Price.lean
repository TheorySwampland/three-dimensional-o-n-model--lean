module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Flat

/-! A moved price yields the same price on the ordinary translated table, with the factor two already included in the definition of admissible images. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free

open QFTInfra.Foundation Critical NonGaussian Filter Network
open Stress (position)
open Stress.Fixed (Observable IsBoundedObservable prediction prediction_nonneg prediction_smul
  prediction_add_le)
open Stress.Fixed.Construction.ContactGrid (spinWord spinWord_bounded)
open Equator.Rigid (axialUnit)
open Mobius (Table)
open Mobius.Table (Mesh Converges Priced monic clean_monic sample sample_bounded sample_smul
  tracks_cell)
open scoped Topology Classical

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {n : ℕ} {x : Config 2 n} {R M : ℝ} {m : Mesh ν S p Q R}
    {hν : IsFreeBoundaryState betaChi ν} {T : Table} {Z : ℕ → Table}

open Mobius.Table (Clean Moved place clean_place clean_mono)
variable {c : Point 2} {Δ r : ℝ}

theorem price (hS : IsRawField S) (hp : p ≠ 0) (hr : 0 < r)
    (hc : T ∈ Clean (Mobius.Ball c r)) (hm : Moved hν S p Q Δ T c r M) :
    place (-c) T ∈ Clean (Metric.ball 0 (2*r)) ∧ Priced hν S p Q (place (-c) T) (2*r) M := by
  obtain ⟨Z,hZ,hb⟩ := flat hr hc hm
  refine ⟨clean_mono ?_ (clean_place (-c) hc),closed_price hS hp (mul_pos two_pos hr) hZ hb⟩
  rintro _ ⟨x,hx,rfl⟩
  rw [mem_ball_zero_iff]
  change ‖x + -c‖ < 2*r
  rw [← sub_eq_add_neg,two_mul]
  exact (Current.Multiple.norm_le_radius _).trans_lt
    (lt_trans hx (lt_add_of_pos_right _ hr))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free
end
