module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Relay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frozen.Bare

/-! Match the ordinary reading by testing the real tensor at every point before the sum over markings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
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

open Network Network.Flow
open Shield.Final.Frozen (Row line points Realized rows Stable)
open Acceleration.Bundle (Activity)
variable {ι : Type} {Φ : Frame ι} {η : Wide} {a : ℕ} {q₀ : ℝ}
    {P₀ : Slot.Mass Φ u →L[ℝ] Slot.Mass Φ u}
    {y : ℕ → Activity Φ u r} {g₀ : Finset Site → ℂ}
    {f : ℕ → Finset (Finset Site) → Row Φ u r → ℝ}

structure Pointwise (g : Acceleration.Cluster.Scheme Φ u r H δ m a) (η : Wide)
    (P₀ : Slot.Mass Φ u →L[ℝ] Slot.Mass Φ u) (U : ℕ → Finset Site) (N : ℕ)
    (f : ℕ → Finset (Finset Site) → Row Φ u r → ℝ) : Prop where
  realized : ∀ j ≤ N, ∀ T ∈ packets H (labels H U (j+1)), Realized T (f j T)
  same : ∀ j < N, ∀ T ∈ packets H (labels H U (j+2)),
    ∀ (c : Draw.Choice m H (labels H U (j+1)) T) w,
      f (j+1) T (rows g η P₀ c (points η w)) = f j (Draw.assemble c) (points η w)

variable {g : Acceleration.Cluster.Scheme Φ u r H δ m a}

theorem Pointwise.matching (h : Pointwise g η P₀ U N f) (hs : Stable P₀)
    (h₀ : ∀ T ∈ packets H (labels H U 1), g₀ (support T) = ↑(f 0 T (line q₀ (y 0))))
    (hl : ∀ j < N, ∀ X ∈ labels H U (j+2), line q₀ (y (j+1)) X =
      ∑ i : ↥(Draw.choices m H (labels H U (j+1)) X),
        Draw.selected g η q₀ (Acceleration.Bundle.duplicate Φ u r P₀ (y j)) i)
    (hj : j ≤ N) (ht : T ∈ packets H (labels H U (j+1))) :
    relay m H U g₀ j T = ↑(f j T (line q₀ (y j))) := by
  induction j generalizing T with
  | zero => exact h₀ _ ht
  | succ j ih =>
    have hm := Shield.Final.Frozen.bare g η P₀ (x := y j) (y := y (j+1))
      (q := q₀) (S := labels H U (j+1)) (k := fun c => f j (Draw.assemble c)) hs
      (fun X hx => hl _ hj X ((mem_packets.mp ht).1 hx))
      (mem_packets.mp ht).2 (h.realized _ hj T ht)
      (fun c => (h.realized j (by omega) _ (below g.geometry ht c)).test)
      (h.same j hj T ht)
    rw [relay,hm,Complex.ofReal_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [ih (by omega) (below g.geometry ht c),Complex.real_smul,Complex.ofReal_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct
end
