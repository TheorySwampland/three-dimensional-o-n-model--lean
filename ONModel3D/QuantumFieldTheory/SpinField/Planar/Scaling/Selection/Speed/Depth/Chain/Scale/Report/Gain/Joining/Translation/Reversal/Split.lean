module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Analytic

/-! The extraction reads only the actual table on subregions of the current domain, even after a marked deletion. -/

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

def Smooth (t : ℂ) (X : Finset Site) (q : ℂ → Reading) :=
  ∀ D, support D ⊆ X → AnalyticAt ℂ (fun z => q z D) t

theorem Smooth.table (h : Smooth t X q) (H : ℝ) :
    Local t X (fun z => Reversal.table H (q z)) :=
  fun Y hy => h _ ((support_split H Y).subset.trans hy)

theorem Smooth.mask (h : Smooth t X q) (D : Finset (Finset Site)) :
    Smooth t X (fun z => Reversal.mask D (q z)) := by
  intro T ht
  by_cases he : T ⊆ D
  · simp only [Reversal.mask,ite_eq_left he]
    exact h _ ht
  simp only [Reversal.mask,ite_eq_right he]
  exact analyticAt_const

theorem Smooth.gas (h : Smooth t X q) (H : ℝ) : Local t X (fun z => Reversal.gas H (q z)) := by
  intro Y hy
  unfold Reversal.gas scalars
  refine analyticAt_fun_prod _ fun Q hQ => h _ ?_
  intro x hx
  have hh : x ∈ Q := by simpa [support] using hx
  exact hy ((support_split H Y).subset (subset_support hQ hh))

theorem Smooth.residual (h : Smooth t X q) (hf : Smooth t X q')
    (hr : Regular t (Reversal.gas H (q t)) X) :
    Smooth t X (fun z => normalizedPacket z H (Reversal.gas H (q z)) (q' z)) :=
  fun _ hD => (h.gas H).divide (hf.table H) hr _ hD

theorem Smooth.marked (h : Smooth t X q) (hf : Smooth t X q')
    (hr : Regular t (Reversal.gas H (q t)) X) (D : Finset (Finset Site)) :
    Smooth t X (fun z => markedAt H z (q z) D (q' z)) :=
  h.residual (hf.mask D) hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
