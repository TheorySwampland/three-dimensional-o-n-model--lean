module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Pack

/-! Use both private predictions along the actual route, then identify the coarse table using stationarity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore

open Finset Critical Reference
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Trace (Local Strict window window_iff)
open Carrier (inside splice discrepancy border)
open Meet.Reading (project)
open Meet.Mixing (mean)
local notation "LettersOn" => Chain.Scale.Report.Gain.Trace.Pattern
open scoped Classical
open Joining.Passage.Prediction (apply apply_bound mean_bound Accurate Probe sample replace)
open Magnetic.Word.Random (Kernel)
open UniqueCFT.Report (Law)
open Carrier.Balance (batch)
open Stress.Fixed.Construction.Mesh.Root
open Block (width region index)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Trace (Buffered Fixed pack Packed cells_pack)
open Joining.Passage.Prediction (route charge)
open Carrier.Tier (Route)
open Meet.Taylor (table)

variable {A Y : Type} [Fintype A] {m n H : ℕ} {V I O W T : Finset Site} {E D c κ : ℝ}
    {K : Channel (width m) A}

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {p : Letters A} {M : Report (LettersOn A V) Y}

variable {r : Route A (Word A m)}

set_option maxHeartbeats 850000 in
theorem layer (hc : Meet.Mixing.Interior K) (hr : r.kernel = Meet.Terminal.rule hc 0)
    (hp : Strict p) (ha : Fixed m r κ c D p) (hD : 0 ≤ D) (hn : 16 ≤ n)
    (hi : Buffered (I.image (index 0 m)) W (r.length*n))
    (ho : Buffered (O.image (index 0 m)) T (r.length*n))
    (hw : W ⊆ V) (ht : T ⊆ V) (hd : Disjoint W T)
    (hm : Contracts M) (hf : Forecast (table p hp V) M W T E) :
    Forecast (table p hp (region 0 m V)) (unpacked m (prior (Meet.Terminal.rule hc 0) M))
      I O (E + 3*charge r.length V c D n) := by
  have hx := cells_pack p m
  have hb := ha.shield _ hx
  obtain ⟨R,hR,h₁⟩ := route r (hx.strict hp) hD hn hb hi ho hw ht hd
  obtain ⟨S,hS,h₂⟩ := route r (hx.strict hp) hD hn hb ho
    (I := O.image (index 0 m)) (O := ∅) (W' := ∅)
    (fun i hi => (notMem_empty i hi).elim) ht (empty_subset _) (disjoint_empty_right _)
  have he : (table _ (hx.strict hp) V).bind (batch r.kernel) = table p hp V := by
    ext y
    exact (congrFun (congrFun (ha.fixed _ hx) V) y).symm
  rw [← hr]
  refine unpack_forecast hp hx (pull h₁ h₂ hR hS hm ?_)
  rwa [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
