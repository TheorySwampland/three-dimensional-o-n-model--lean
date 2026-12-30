module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Record.Continuity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Record.Book

/-! Predicted source on corrected records. Only the limiting
channel is required to factor through the report route. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Filter Finset Reference
open UniqueCFT.Report (Law)
open Carrier.Balance
open Real (log)
open scoped Classical Topology

namespace History

variable {X Y F C U A : Type} {V : Finset Site}

variable {ι : Type*} {L : Filter ι}

variable [Fintype F] [Fintype U] {P : ι → Law (↥V → F)} {Q : Law (↥V → F)}
    {K : ι → F → Law U} {J : F → Law U}

theorem score_limit (hp : ∀ x, Tendsto (fun i => (P i).mass x) L (𝓝 (Q.mass x)))
    (hk : ∀ x u, Tendsto (fun i => (K i x).mass u) L (𝓝 ((J x).mass u)))
    (μ : Schedule) (l : List (Stage (F × U))) (v : ↥V) (y : ↥V → F × U) :
    Tendsto (fun i => score μ l (P i) (K i) v y) L (𝓝 (score μ l Q J v y)) :=
  ((Real.continuousAt_log ((J (y v).1).positive (y v).2).ne').tendsto.comp
    (hk (y v).1 (y v).2)).add (fee_limit (tape_limit hp hk) μ v y l)

variable [Fintype A]

/-- Conditional prediction of the true joint source. -/
def correction (b : U → A) (l : List (Stage (F × U))) (μ : Schedule)
    (P : Law (↥V → F)) (K : F → Law U) (T : Law (↥V → A)) (v : ↥V) :=
  poster (tape P K) T (lastWord b) (score μ l P K v)

theorem correction_limit {T : ι → Law (↥V → A)} {T₀ : Law (↥V → A)}
    (hp : ∀ x, Tendsto (fun i => (P i).mass x) L (𝓝 (Q.mass x)))
    (hk : ∀ x u, Tendsto (fun i => (K i x).mass u) L (𝓝 ((J x).mass u)))
    (ht : ∀ y, Tendsto (fun i => (T i).mass y) L (𝓝 (T₀.mass y)))
    (b : U → A) (l : List (Stage (F × U))) (μ : Schedule) (v : ↥V) (y : ↥V → A) :
    Tendsto (fun i => correction b l μ (P i) (K i) (T i) v y)
      L (𝓝 (correction b l μ Q J T₀ v y)) := by
  unfold correction poster Meet.Prefix.collect
  exact (tendsto_finsetSum _ fun z _ =>
    (tape_limit hp hk z).mul (score_limit hp hk μ l v z)).div (ht y) (T₀.positive y).ne'

end History

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
