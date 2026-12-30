module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Record.Pull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Marginal

/-! Continuity of the disclosure logarithms in any fixed box.
Each complete record has strictly positive reference mass. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Filter Finset Reference
open UniqueCFT.Report (Law)
open Carrier.Balance
open Real (log)
open scoped Classical Topology

namespace History

variable {X Y F C U A : Type} {V : Finset Site}

variable {ι : Type*} {L : Filter ι}

theorem change_limit (μ : Schedule) (v : ↥V) {f : ι → Finset Site → ℝ} {g : Finset Site → ℝ}
    (h : ∀ S, Tendsto (fun i => f i S) L (𝓝 (g S))) :
    Tendsto (fun i => μ.change V v.val (f i)) L (𝓝 (μ.change V v.val g)) := by
  simp only [Schedule.change,μ.expand v.property]
  exact tendsto_finsetSum _ fun S _ => ((h S).sub (h (insert v.val S))).const_mul _

variable [Fintype X] {p : ι → Law (↥V → X)} {q : Law (↥V → X)}

theorem Stage.limit (h : ∀ x, Tendsto (fun i => (p i).mass x) L (𝓝 (q.mass x)))
    (s : Stage X) (x : ↥V → X) (S : Finset Site) :
    Tendsto (fun i => log (s.prob (p i) x S)) L (𝓝 (log (s.prob q x S))) := by
  have ht : Tendsto (fun i => s.prob (p i) x S) L (𝓝 (s.prob q x S)) := by
    unfold Stage.prob Law.mean
    exact tendsto_finsetSum _ fun y _ => (h y).mul_const _
  exact (Real.continuousAt_log (s.pos q x S).ne').tendsto.comp ht

theorem fee_limit (h : ∀ x, Tendsto (fun i => (p i).mass x) L (𝓝 (q.mass x)))
    (μ : Schedule) (v : ↥V) (x : ↥V → X) (l : List (Stage X)) :
    Tendsto (fun i => fee μ (p i) x v.val l) L (𝓝 (fee μ q x v.val l)) := by
  induction l with
  | nil => exact tendsto_const_nhds
  | cons s l ih =>
    simp only [fee]
    exact (change_limit μ v (s.limit h x)).add ih

variable [Fintype F] [Fintype U] {P : ι → Law (↥V → F)} {Q : Law (↥V → F)}
    {K : ι → F → Law U} {J : F → Law U}

theorem tape_limit (hp : ∀ x, Tendsto (fun i => (P i).mass x) L (𝓝 (Q.mass x)))
    (hk : ∀ x u, Tendsto (fun i => (K i x).mass u) L (𝓝 ((J x).mass u)))
    (y : ↥V → F × U) :
    Tendsto (fun i => (tape (P i) (K i)).mass y) L (𝓝 ((tape Q J).mass y)) :=
  (hp (Prod.fst ∘ y)).mul (tendsto_finsetProd univ fun a _ => hk (y a).1 (y a).2)

end History

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
