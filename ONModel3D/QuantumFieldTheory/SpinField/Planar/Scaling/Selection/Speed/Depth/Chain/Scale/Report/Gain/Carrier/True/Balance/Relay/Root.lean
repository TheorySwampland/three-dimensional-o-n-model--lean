module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Turn.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Law

/-! Recover the original energy and central test from their bounded replacements on the receiving marginal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory Reference UniqueCFT.Report
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine group)
open Meet.Reading (Hilbert)
open Meet.Taylor (table logChange loss)
open Meet.Restart.Layer (translate)
open Feedback (summed)
open Real (exp)
open Critical.Cut (box_subset)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : Precision} {p q : Letters A} {hp : ∀ S x, 0 < entries p S x}
    {hq : ∀ S x, 0 < entries q S x} {hh : Homogeneous q}
    {m s n a N I k i j : ℕ} {c d D b M κ : ℝ}
    {f g H : ∀ r, Word A r → ℝ}
open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
open Recovery.Layer.Band.Tree (le_combine)
variable {U Z : Type} [Fintype U] {J : Word A m → Law U} {z : Word A m × U → Z}
    {t l : ℕ} {e y : ℝ} {E F : Word (Word A m × U) N → ℝ}

def cellHistory (P : Precision) (m s : ℕ) (H : ∀ r, Word A r → ℝ)
    (x : Word (Word A m × U) s) := localBlock P m s H (Prod.fst ∘ x)

omit [Fintype A] [Fintype U] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem placed_root (P : Precision) (H : ∀ r, Word A r → ℝ) (hs : s ≤ N) :
    placed (cellHistory P m s H) N 0 =
      (Ring.root P H hs : Word (Word A m × U) N → ℝ) := by
  funext x
  have hw : StatisticalMechanics.move 0 (box s) ⊆ box N := by
    rw [Tier.move_zero]
    exact box_subset hs
  rw [placed,dite_eq_left hw,crop_zero (box_subset hs)]
  rfl

omit [Fintype A] [Fintype U] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem placed_root_read (P : Precision) (H : ∀ r, Word A r → ℝ) :
    ReadsOn (fun i : ↥(box N) => i.val ∈ box s)
      (placed (cellHistory P m s H) N 0 : Word (Word A m × U) N → ℝ) :=
  placed_reads (Critical.mem_box_norm.mpr (by simp) : (0:Site) ∈ box 0) (by omega) _

theorem Annuli.uncut (h : Annuli P (Ring.record hq J N) z k s (t+1))
    (hh : Homogeneous q) (hk : 0 < k) (hu : JetBudget P (t+1))
    (hj : Fibre.order (t+1) k ≤ j) (hs : 16 ≤ s)
    (hn : 7*Ring.radius s (t+1) ≤ n) (hN : Ring.cover (t+1) s ≤ N)
    (hw : Within P (combine N m))
    (he : 0 < e) (hy : y ≤ P.H) (hH : Decays q ((P.reserve+1)*j) e y H)
    (ht : exp (-(e*s)) ≤ P.E) (hF : ∀ x, |F x| ≤ P.H^6)
    (hd : Boundary P (Ring.record hq J N) j n F (energy (stub P H s) (combine N m) ∘ Fibre.fine))
    (hi : i ≤ t+1) :
    Moment (Ring.record hq J N) k (P.err (Fibre.exponent i+24)) (fun x =>
      Fibre.response (Ring.record hq J N) (terminal z) i F (placed (cellHistory P m s H) N 0) x -
      Fibre.response (Ring.record hq J N) (terminal z) i
        (energy H (combine N m) ∘ Fibre.fine) (central m N H ∘ Fibre.fine) x) := by
  have hr := Ring.radius_le s (t+1)
  have hn' := le_combine N m
  have hN' := hN
  unfold Ring.cover at hN'
  have ha := (order_mono k hi).trans hj
  have hf := hH.mono (Nat.mul_le_mul_left _ ha) le_rfl le_rfl
  have hb := Ring.cut_panel hq J hh (Fibre.order_pos i hk) he hy hf ht (N := N) (by omega) hw i
  have hc := Ring.cut_root hq J hh (Fibre.order_pos i hk) he hy hf ht (by omega : s ≤ N) hw
  rw [← placed_root] at hc
  have h₁ := h.replace hs hn hN hw hk (placed_root_read P H)
    (fun x => (hc.uniform x).trans (P.pow_mono (by decide))) hF hd hj hu hi
  have h₂ := (hu.degree i hi).cut hk (terminal z) hb hc
  exact (h₁.chain h₂.reverse hk).relax (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
