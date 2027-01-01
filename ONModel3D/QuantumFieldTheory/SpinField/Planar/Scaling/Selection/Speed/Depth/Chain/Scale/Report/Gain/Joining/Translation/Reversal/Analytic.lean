module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Rise

/-! Division on finite supports remains analytic at zero because the diagonal factor is the local hard-core pressure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


open Vacuum (pieces distant)
open Translation.Packet (Reading labels packets mem_packets total value)
open Stress.Fixed.Construction.Mesh.Root
open Shield.Frontier.Letter (Mesh Register)
open Precision.Count (Connected)
open scoped Classical Topology
open Real (exp)
open Filter Metric

variable {m j n N ℓ k p : ℕ} {H r u δ s B c v : ℝ} {t : ℂ}
    {U U' : ℕ → Finset Site} {M X W : Finset Site}
    {D S P V : Finset (Finset Site)} {z b : Reading}
    {q q' : ℂ → Reading} {w : ℕ → Finset Site → ℂ}
    {R : Register Site}

variable {a f : ℂ → Finset Site → ℂ}

def Local (t : ℂ) (X : Finset Site) (a : ℂ → Finset Site → ℂ) :=
  ∀ Y ⊆ X, AnalyticAt ℂ (fun z => a z Y) t

theorem Local.pressure (h : Local t X a) :
    AnalyticAt ℂ (fun z => Reversal.pressure z (a z) X) t := by
  unfold Reversal.pressure
  exact analyticAt_fun_sum _ fun Y hY => (analyticAt_id.pow _).mul (h Y (mem_powerset.mp hY))

theorem Local.marginal (h : Local t X a) (Y : Finset Site) :
    AnalyticAt ℂ (fun z => Reversal.marginal z (a z) X Y) t := by
  unfold Reversal.marginal
  exact analyticAt_fun_sum _ fun Z hz => (analyticAt_id.pow _).mul
    (h Z (mem_powerset.mp (mem_filter.mp hz).1))

theorem Local.restrict (h : Local t X a) (hM : M ⊆ X) : Local t M a :=
  fun _ hh => h _ (hh.trans hM)

theorem Local.divide (ha : Local t X a) (hf : Local t X f)
    (hr : Regular t (a t) X) :
    Local t X (fun z => Reversal.divide z (a z) (f z)) := by
  intro Y hy
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    simp only [recurrence (X := Y),smul_eq_mul]
    refine ((ha.restrict hy).pressure.inv (hr Y hy)).mul ((hf _ hy).sub ?_)
    refine analyticAt_fun_sum _ fun Z hz => ?_
    have hs := mem_ssubsets.mp hz
    exact ((ha.restrict hy).marginal Z).mul (ih Z hs (hs.1.trans hy))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
