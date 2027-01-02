module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Recovery.Tracker
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Recovery.Uniqueness

/-! Each aligned pair of measured kernels inherits stability from the same two reference sums. Restriction to a finer cluster keeps the tables, weights, and measured readers unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery

open Filter Meet Network Resolve
open Selection.Path Selection.Path.Series
open scoped Classical Topology

variable (out : Bool)
variable {P Z X D E : Type}
    [MeasurableSpace P] [DiscreteMeasurableSpace P]
    [MeasurableSpace Z] [DiscreteMeasurableSpace Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ℕ} {w : ℕ → ℝ} {b m : ℕ → ℕ} {k n : ℕ} {γ η : ℝ}
    {T : Line.Trace X P} {W : Line.Trace X Z}
    {H : E →L[ℝ] E}
    {L : Table.Map P →L[ℝ] E →L[ℝ] E} {M : Table.Map Z →L[ℝ] E →L[ℝ] E}
    {c d : ℕ → ℝ} {J : Family ℕ X (Both (D →L[ℝ] E))}
    {u : ℕ → Signal X D E}

local notation "Hist" => Both (D →L[ℝ] E)

set_option maxHeartbeats 2000000
set_option maxRecDepth 4500
set_option synthInstance.maxSize 1536

variable {r : Weights k γ η} {g : Filter ℕ}
    {K : ℕ → Table.Map (P × ℕ)} {Q : ℕ → Table.Map (Z × ℕ)}
    {a : Table.Map (P × ℕ)} {e : Table.Map (Z × ℕ)}
    {R : Ledger l w T K r} {S : Ledger l w W Q r}

omit [DiscreteMeasurableSpace P] in
def finer (hg : g ≤ l) (R : Ledger l w T K r) : Ledger g w T K r :=
  fun i => ⟨(R i).ρ,(R i).σ,(R i).time,(R i).shell,(R i).extra,(R i).charge,
    (R i).table,fun n => ((R i).bounded n).mono hg,
    fun B => ((R i).actual B).filter_mono hg,(R i).small.mono hg⟩

def Lower (r : Weights k γ η) (H : E →L[ℝ] E)
    (L : Table.Map P →L[ℝ] E →L[ℝ] E) (M : Table.Map Z →L[ℝ] E →L[ℝ] E)
    (c d : ℕ → ℝ) (a : Table.Map (P × ℕ)) (e : Table.Map (Z × ℕ)) : Prop :=
  ∃ C ≥ (1:ℝ), ∀ i (v : ℤ → E) A B, Rated (r.rate i) v A →
    Rated (r.rate i) ((fun t => H (v t)) - total out k 1 L c a v + total out k 0 M d e v) B →
    Rated (r.rate i) v (C*B)

theorem regular [CompleteSpace E]
    (hw : PositiveScale l w) (hb : Tendsto b l atTop)
    (hk : Tendsto K l (𝓝 a)) (hq : Tendsto Q l (𝓝 e))
    (hr : Tracked R b m) (hs : Tracked S b m)
    (hc : ∀ j, |c j| ≤ (1/2:ℝ)^j) (hd : ∀ j, |d j| ≤ (1/2:ℝ)^j)
    (he : Lower out r H L M c d a e) :
    Regular l w r.rate H (motion out w b m k 1 L c T) (motion out w b m k 0 M d W) := by
  obtain ⟨C,hC,h⟩ := he
  exact ⟨criterion hw (fun i => (r.interval i).1) (fun i => (r.grows i).le) hC
      (hr.perturbs out 1 L hw hb hk hc) (hs.perturbs out 0 M hw hb hq hd) h,
    hr.pays out 1 L hc,hs.pays out 0 M hd,hr.zero out 1 L c,hs.zero out 0 M d⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery
end
