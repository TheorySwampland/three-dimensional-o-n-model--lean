module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Bill
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Point

/-! The ordinary integral is the final partition times the single initial vacuum. No layer contributes an independent scalar. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct

open Reference Finset
open scoped Classical
open Acceleration.Register (Geometry support)
open Translation.Packet (labels)
open Normalize (Factored lifted)

variable {m N : ℕ} {H r u δ κ v B y : ℝ} {t α : ℂ}
    {U : ℕ → Finset Site} {M : Finset Site} {w : ℕ → Finset Site → ℂ}
    {A : Type} [MeasurableSpace A] {Z : Tilt A}
    {g f q : Finset Site → ℂ}

theorem terminal_eq (geo : Geometry m H r u δ) (hp : Packet.Plain m H U N Z) :
    evaluate t g Z.zone = partition m H U (read g) t N := by
  rw [← partition_eq (N := N) (U := U) geo (fun i hi => hp.parents _ (Nat.succ_pos i) (by omega)),
    all geo.positive.le,partition,labels,rise,hp.start]

theorem End.nonzero {c : ℝ} {d : Finset Site → ℝ}
    (h : End m H U N (read g) t d c)
    (geo : Geometry m H r u δ) (hp : Packet.Plain m H U N Z) (he : g ∅ = 1)
    (hc : 1 ≤ Real.exp (c*N)) : evaluate t g Z.zone ≠ 0 := by
  rw [terminal_eq geo hp]
  have hv : read g ∅ = 1 := by simpa [read,support] using he
  exact Packet.terminal_ne hc h.nonneg h.small (rise_empty hv N) h.bound

theorem Bill.nonzero (h : Bill m H U N Z M t g f w κ v B y)
    (geo : Geometry m H r u δ) (hy : 1 ≤ y) :
    evaluate t g Z.zone ≠ 0 := by
  obtain ⟨d,c,hh,he,_⟩ := h.terminal
  exact he.nonzero geo h.plain h.empty (hy.trans hh)

theorem Bill.physical (h : Bill m H U N Z M t g f w κ v B y)
    (geo : Geometry m H r u δ) (hd : Z.partition t = evaluate t q Z.zone)
    (hp : Factored Z.zone t α q g) :
    Z.partition t = α * partition m H U (read g) t N := by
  rw [hd,lifted hp,terminal_eq geo h.plain]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct
end
