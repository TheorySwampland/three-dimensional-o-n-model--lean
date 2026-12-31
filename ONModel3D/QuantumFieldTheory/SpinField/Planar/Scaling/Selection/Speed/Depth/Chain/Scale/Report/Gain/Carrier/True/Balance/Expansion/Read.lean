module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Setup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Variation.Panel

/-! Read the actual left posterior against a bounded local test. The
right coefficients use the small representative common to every layer. -/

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

open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
open Recovery.Layer.Band.Tree (extract)
open Tier (Route)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Taylor (kernel)

variable {U Z : Type} [Fintype U] {J : Word A m → Law U} {z : Word A m × U → Z}
    {v : Law (Word (Word A m × U) N)} {E W : Word (Word A m × U) N → ℝ}

variable [Nonempty A] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {q' : Letters A} {hq' : ∀ S x, 0 < entries q' S x}
    {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {ρ : Route A (Word A m)} {β : U → A} {G : Book (Word A m) U} {C : ℝ}

set_option maxHeartbeats 500000 in
omit [Nonempty A] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U] in
theorem JetSetup.history (h : JetSetup P κ y d D e b c C u a t m k j I s N)
    (hκ : 0 < κ) (he : 0 < e) (hb : 0 < b) (hc₀ : 0 < c) (hC : 0 ≤ C)
    (hk : 0 < k) (hj : Fibre.order (t+1) k ≤ j)
    (hl : Lower p κ) (hl' : Lower q κ) (hhp : Homogeneous p) (hhq : Homogeneous q)
    (hdis : distance (2*((t+2)*j)) a p q ≤ y)
    (hf : Relative.Calibrated p I d D f) (hg : Relative.Calibrated q I d D g)
    (hH : Decays q (2*I) e y H)
    (hZ : Couple.Shifts hhq (2*I) b (y^(-(u:ℝ)))
      (summed q (Relative.variation p q f g) - summed q H))
    (hdisp : Display (blockTable q (positive hl' hκ) m) J β hq' c C)
    (hW : ReadsOn (fun i : ↥(box N) => i.val ∈ box s) W) (hW' : ∀ x, |W x| ≤ P.H^5) :
    let R := Ring.record (positive hl hκ) J N
    let S := Ring.record (positive hl' hκ) J N
    Moment S k (y^(((t+1:ℕ):ℝ)/2)) (fun x =>
      Balance.expect R (terminal (β ∘ Prod.snd)) W x -
        posteriorJet S (terminal (β ∘ Prod.snd)) (t+1)
          (Carrier.energy H (combine N m) ∘ Fibre.fine) W x) := by
  have h₁ := hH.mono (h.order.trans (by omega)) le_rfl le_rfl
  have h₂ := hZ.mono (h.enough.le.trans (by omega)) le_rfl le_rfl
  have h₃ := (h.window.boundary hκ hl hl' hhp hhq hdis hf hg h.enough h.large
    (Ring.radius_le s (t+1)) h.fits h.small he h.energy h₁ hb h.primitive h₂).history J
  have hj₀ : 0 < j := lt_of_lt_of_le (by decide) h.enough.order
  have h₄ := h.window.history hκ hl hl' hj₀ hdis J
  have h₅ := (h.window.block hκ hl hl' hj₀ hdis).2.1
  have h₆ := hdisp.annuli hc₀ hC h.large h.separate (t+1) N
  have hN : Ring.cover (t+1) s ≤ N := by unfold Ring.cover; have := h.fits; omega
  exact (h₆.posterior (hq := positive hl' hκ) (J := J) (H := H) h.large le_rfl hN h.window.size hk hW hW' h₄ h₃
    (fun x => by simp only [Ring.record,tape_log]; exact h₅ _)
    hj h.budget hhq he h.small h.energy h₁).mono h.accuracy

set_option maxHeartbeats 500000 in
theorem JetSetup.read (h : JetSetup P κ y d D e b c C u a t m k j I s N)
    (hκ : 0 < κ) (he : 0 < e) (hb : 0 < b) (hc₀ : 0 < c) (hC : 0 ≤ C)
    (hk : 0 < k) (hj : Fibre.order (t+1) k ≤ j)
    (hl : Lower p κ) (hl' : Lower q κ) (hhp : Homogeneous p) (hhq : Homogeneous q)
    (hdis : distance (2*((t+2)*j)) a p q ≤ y)
    (hf : Relative.Calibrated p I d D f) (hg : Relative.Calibrated q I d D g)
    (hH : Decays q (2*I) e y H)
    (hZ : Couple.Shifts hhq (2*I) b (y^(-(u:ℝ)))
      (summed q (Relative.variation p q f g) - summed q H))
    (tr : Track A ρ J β G) (hr : ρ.kernel = Meet.Terminal.rule hc 0)
    (hdisp : Display (blockTable q (positive hl' hκ) m) J β hq' c C)
    (X : Word A N → ℝ) (hx : ∀ x, |X x| ≤ 1)
    (hloc : ReadsOn (fun i : ↥(box N) => i.val ∈ box s) X) :
    Moment (table q' hq' (box N)) k (y^(((t+1:ℕ):ℝ)/2))
      (Variation.predict (positive hl hκ) (box_subset (le_combine N m))
        (Meet.Terminal.support hc N) X -
       ∑ i ∈ range (t+1+1), posterior hc (positive hl' hκ) N i H X) := by
  let Y := (X ∘ extract (le_combine N m)) ∘
    (Fibre.fine : Word (Word A m × U) N → Word A (combine N m))
  have hY : ReadsOn (fun i : ↥(box N) => i.val ∈ box s) Y := by
    intro x y he
    exact hloc _ _ fun i hi => Ring.fine_read he ⟨i.val,box_subset (le_combine N m) i.property⟩ (box_subset (le_combine s m) hi)
  have hu := h.history hκ he hb hc₀ hC hk hj hl hl' hhp hhq hdis hf hg hH hZ hdisp hY
    (fun x => (hx _).trans (P.pow_one_le _))
  rw [← (hdisp.send N).moment]
  refine hu.dom fun x => le_of_eq (congrArg abs ?_)
  rw [Pi.sub_apply,Finset.sum_apply]
  refine congrArg₂ (· - ·) (Fibre.read tr hr (positive hl hκ) x (X ∘ extract (le_combine N m))).symm ?_
  exact sum_congr rfl fun i _ => (Fibre.posterior tr hr (positive hl' hκ) x H i X).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
