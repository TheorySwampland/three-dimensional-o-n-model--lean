module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average.Code

/-! After the cutoff the unique surviving marked branch is the empty selection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average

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

open Turn
open Turn.Draw (Marked)
variable {T : Finset (Finset Site)} {v₀ : Marked}

open Translation.Packet (capacity allowance)
variable {α : ℂ} {ω : Finset Site → ℂ}

open Draw (Atom atoms code label visible accepted)
variable {f₀ : Marked → ℂ} {a K : ℝ}

open Translation.Packet (grid grid_capacity)
open Attach (Layers)
variable {g₀ : Marked → ℂ}

def kept (m : ℕ) (H : ℝ) (S : Finset (Finset Site)) (M : Finset Site)
    (ω : Finset Site → ℂ) (f : Marked → ℂ) (ℓ j : ℕ) :=
  if j ≤ ℓ/4 then collected m H S M ω f else f Draw.empty

theorem kept_eq (hH : 0 ≤ H) :
    kept m H S M ω f₀ ℓ j =
      Attach.retained (grid (visible S m) hH) (atoms S) (label m) M
        (unit ω) (pull (branches m H S M) f₀) ℓ j := by
  rw [Attach.retained,← Draw.accepted_eq S m hH M,kept]
  split
  · rename_i hj
    rw [coded]
    refine sum_congr rfl fun V hv => ?_
    have hh := mem_powerset.mp (mem_filter.mp hv).1
    rw [saved,Attach.keep,ite_eq_left hj,ite_eq_left hh]
  rename_i hj
  have he : Draw.empty ∈ branches m H S M := Draw.empty_mem ..
  have hh := Draw.accepted_code (mem_filter.mp he).1
  rw [Draw.code_empty] at hh
  rw [sum_eq_single_of_mem ∅ hh,prod_empty,one_mul,saved,ite_eq_left (empty_subset _),
    ← Draw.code_empty,pull_code he]
  intro V _ hn
  rw [saved,Attach.keep,ite_eq_right hj,ite_eq_right (fun h => hn (subset_empty.mp h)),mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average
end
