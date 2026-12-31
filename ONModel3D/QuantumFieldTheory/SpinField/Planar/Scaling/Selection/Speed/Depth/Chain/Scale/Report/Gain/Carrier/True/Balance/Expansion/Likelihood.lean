module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Boundary

/-! Recover the fine log likelihood on a large panel up to a clipped
exterior term, keeping the small representative chosen on the receiving law. -/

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

open Meet.Taylor (logCost ratioCost)
open Meet.Reading (positive)
open Recovery.Layer.Band.Tree (le_combine)
variable {u l t r : ℕ} {e y : ℝ}

theorem large_room (m : ℕ) (hs : 16 ≤ s) (hr : s ≤ r) (hN : 64*r ≤ N) :
    Room m s (16*r) (7*r) N := by
  have h := room m (hs.trans hr) hN
  exact ⟨by omega,by omega,h.inner,hr.trans h.cutoff,h.size⟩

theorem JetWindow.boundary (h : JetWindow P κ y a t m N)
    (hκ : 0 < κ) (hl : Lower p κ) (hl' : Lower q κ)
    (hhp : Homogeneous p) (hhq : Homogeneous q)
    (hdis : distance (2*((t+2)*k)) a p q ≤ y)
    (hf : Relative.Calibrated p I d D f) (hg : Relative.Calibrated q I d D g)
    (hu : Sufficient P k I s d D) (hs : 16 ≤ s) (hr : s ≤ r) (hN : 64*r ≤ N)
    (hy : y ≤ P.H) (he : 0 < e) (ht : exp (-(e*s)) ≤ P.E)
    (hH : Decays q ((P.reserve+1)*k) e y H)
    (hb : 0 < b) (hM : M*exp (-(b*s)) ≤ P.E)
    (hZ : Couple.Shifts hhq k b M (summed q (Relative.variation p q f g) - summed q H)) :
    let U := blockTable p (Meet.Reading.positive hl hκ) m N
    let V := blockTable q (Meet.Reading.positive hl' hκ) m N
    Boundary P V k (7*r) (logChange U V) (energyBlock P s H) := by
  have hk : 1 ≤ k := le_trans (by decide) hu.order
  have hw := large_room m hs hr hN
  have hi := h.floor _ le_rfl
  have hp := Meet.Reading.positive hl hκ
  have hq := Meet.Reading.positive hl' hκ
  have h₁ := log_bulk hu hw h.size hi hκ hp hhp hl hf
  have h₂ := log_bulk hu hw h.size hi hκ hq hhq hl' hg
  obtain ⟨hc,hL,_⟩ := h.block hκ hl hl' hk hdis
  obtain ⟨h₀,ha,_⟩ := hw.size_bound h.size
  have h₃ := (log_bulk_transfer h₁ h₂ hk ha hc).2
  have h₄ := hu.gauge hp hq (by omega) h₀ hf.decays hg.decays
    (fun j hj => (h.fine hκ hl hl' hk hdis (hj.trans
      (le_trans (by omega : s ≤ N) (le_combine N m)))).mono (by decide))
    hy he ht hH hb hM hZ
  exact h₄.energy hq hk h.size hw (by omega) (by omega) hL h₃

theorem Boundary.history {X U : Type} [Fintype X] [Fintype U] {u v : Law (Word X N)}
    {E : Word X N → ℝ} (h : Boundary P v k n (logChange u v) E) (J : X → Law U) :
    Boundary P (tape v J) k n (logChange (tape u J) (tape v J))
      (fun x => E (Prod.fst ∘ x)) := by
  obtain ⟨B,hB,hb,he⟩ := h
  refine ⟨fun x => B (Prod.fst ∘ x),fun x y e => hB _ _ (fun i hi => congrArg Prod.fst (e i hi)),
    fun _ => hb _,?_⟩
  simp only [tape_log]
  exact ((tape_first v J).moment _).mpr he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
