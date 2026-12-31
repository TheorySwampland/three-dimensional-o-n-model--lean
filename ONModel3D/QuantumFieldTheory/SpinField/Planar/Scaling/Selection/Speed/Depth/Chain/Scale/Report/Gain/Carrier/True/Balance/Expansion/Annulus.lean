module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Display
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Likelihood
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Assemble
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Piece

/-! Delete disjoint annuli in the bounded fine energy. The same
exterior term is retained through every deletion. -/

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

/-- Separation is needed on the same finite history for every tested order. -/
def Annuli (P : Precision) (v : Law (Word (Word A m × U) N)) (z : Word A m × U → Z)
    (k s t : ℕ) : Prop :=
  ∀ i ≤ t, ∀ h : box (7*Ring.radius s i) ⊆ box N,
    Shield v z (2*Ring.radius s i) h (P.E^k)

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem Annuli.gap (h : Annuli P v z k s t) (H : ∀ r, Word A r → ℝ)
    (hs : 16 ≤ s) (hn : 7*Ring.radius s t ≤ n) (hN : Ring.cover t s ≤ N)
    (hw : Within P (combine N m))
    (hW : ReadsOn (fun i : ↥(box N) => i.val ∈ box s) W)
    (hi : i ≤ t) (R : Finset (Fin (i+1))) (hR : R.Nonempty) :
    Gap P v z k n (Ring.panel P H s R) W := by
  obtain ⟨l,hl⟩ := hR
  have hj := (Nat.lt_succ_iff.mp l.isLt).trans hi
  obtain ⟨h₁,_,h₂,h₃⟩ := Ring.guard hs hj hN
  have hp : 0 < Ring.radius s l.val := lt_of_lt_of_le (by omega : 0 < s) h₁
  have hr : s ≤ combine N m := (show s ≤ N by omega).trans (le_combine _ _)
  refine ⟨2*Ring.radius s l.val,7*Ring.radius s l.val,box_subset h₂,
    Ring.inner P H R s (Ring.radius s l.val),Ring.outer P H R s (Ring.radius s l.val),?_,h _ hj _,Ring.split P H R hp h₃,
    ?_,?_,Ring.inside_read P H R h₁,?_,Ring.outside_read P H R z hl h₁⟩
  · exact (Nat.mul_le_mul_left _ (Ring.radius_mono s hj)).trans hn
  · exact fun x => (Ring.bounded hw hr H R (box_subset (Ring.inside m hp h₃)) x).trans
      (P.pow_mono (by decide))
  · exact fun x => Ring.bounded hw hr H R sdiff_subset x
  · exact fun x y e => hW x y fun j hj => e j (box_subset (by omega) hj)

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem Annuli.replace (h : Annuli P v z k s t)
    (hs : 16 ≤ s) (hn : 7*Ring.radius s t ≤ n) (hN : Ring.cover t s ≤ N)
    (hw : Within P (combine N m)) (hk : 0 < k)
    (hW : ReadsOn (fun i : ↥(box N) => i.val ∈ box s) W)
    (hb : ∀ x, |W x| ≤ P.H^6) (he : ∀ x, |E x| ≤ P.H^6)
    (hB : Boundary P v j n E (energy (stub P H s) (combine N m) ∘ Fibre.fine))
    (hj : Fibre.order t k ≤ j) (hu : JetBudget P t) (hi : i ≤ t) :
    Moment v k (P.err (Fibre.exponent i+23))
      (fun x => Fibre.response v (terminal z) i E W x -
        Fibre.response v (terminal z) i
          (Ring.panel P H s (∅ : Finset (Fin (i+1)))) W x) := by
  have hr := Ring.radius_le s t
  have h₁ := le_combine N m
  unfold Ring.cover at hN
  have hs₀ : s ≤ combine N m/16 := by omega
  have hf : (Ring.panel P H s (∅ : Finset (Fin (i+1))) : Word (Word A m × U) N → ℝ) =
      energy (stub P H s) (combine N m) ∘ Fibre.fine := funext (Ring.empty P H i hs₀)
  rw [← hf] at hB
  exact hB.replace (hu.degree i hi) hk ((order_mono _ hi).trans hj)
    (Ring.degree P H s m N i U) (h.gap H hs hn hN hw hW hi) he
    (fun x => Ring.bounded hw (by omega : s ≤ combine N m) H _ subset_rfl x) hb

theorem Display.annuli {β : U → A}
    (h : Display (blockTable p hp m) J β hq c D) (hc : 0 < c) (hD : 0 ≤ D)
    (hs : 16 ≤ s) (hd : D*exp (-(c*s)) ≤ P.E^k) (t N : ℕ) :
    Annuli P (tape (blockTable p hp m N) J) (β ∘ Prod.snd) k s t := by
  intro i _ hi F hF hR
  have hl := Ring.radius_le s i
  obtain ⟨g,hg⟩ := h.shield hi (by omega : 2*(2*Ring.radius s i)+32 ≤ 7*Ring.radius s i) F hF hR
  refine ⟨g,fun G hG hG' => (hg G hG hG').trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) hc.le))) hD).trans hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
