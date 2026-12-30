module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Fit.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Fit.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Path.Physical

/-! The two concrete series. The precision of the lower
grid is fixed with the fine letters. The tag grid is chosen for a
given number of additional steps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Fit

open MeasureTheory StatisticalMechanics NonGaussian
open Recovery.Letter
open Piece (Row Heights Index)
open Quantize (Plan)
open Recovery.Layer.Band.Tree (grouped combine)
open Ladder.Cross (Layout Ready)
open Ladder.Path (Series Tests row project)
open Degrade (span Alphabet)
open Lookup.Single (Near)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {q r n N j k l : ℕ}
    {ε d m b Δ : ℝ} {X : Layout ν ε q r m} {e u v : Tag.Gain}
    {H : Type} [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]
    {S : Plan H (volume : Measure (Heights q))}

def words (S : Plan H (volume : Measure (Heights q))) (hΔ : Δ < 3/4) (u : Tag.Gain) (r : ℕ) :
    Series (Alphabet S r) (Alphabet S r) 1 where
  read := Degrade.front S (Cell.order q r) hΔ u
  step _ := ⟨Degrade.parent S (Cell.order q r) hΔ u,rfl⟩

def markers (S : Plan H (volume : Measure (Heights q))) (hΔ : Δ < 3/4) (v : Tag.Gain)
    (r n : ℕ) (m b : ℝ) : Series Tag.Bits (Alphabet S r) n where
  read := Degrade.marked S (Cell.order q r) hΔ v m (Cell.tags q r Δ b n)
  step _ := ⟨Degrade.parent S (Cell.order q r) hΔ v,rfl⟩

theorem span_mono (n : ℕ) : Monotone (span n) :=
  monotone_nat_of_le_succ fun _ => Nat.le_add_left _ _

theorem span_le (n k : ℕ) : n ≤ span n k := span_mono n (Nat.zero_le k)

theorem span_aligned (h : Cell.Aligned q r n) (k : ℕ) : Cell.Aligned q r (span n k) := by
  rw [Degrade.span_eq]
  exact h.left _

structure Fine (X : Layout ν ε q r m) (S : Plan H (volume : Measure (Heights q)))
    (e u : Tag.Gain) (N : ℕ) : Prop where
  ready : Ready X S
  accurate : Degrade.Accurate S r m u.val
  price : ∀ i ≤ N, Erase.price e q r i m u.val e.val ≤ X.D.test.τ/2

theorem Fine.tests (h : Fine X S e u N) (hν : IsFreeBoundaryState betaChi ν) (hΔ : Δ < 3/4)
    (ha : Cell.Aligned q r l) (hz : Scales ν Δ e.val (span (span 1 N) j) l) :
    Tests ν q r m X.D.test.τ (Erase.reader S e ν l r m) (words S hΔ u r) N := by
  intro i hi
  have he : e.val ≤ 1 := e.lt.le.trans (half_le_self zero_le_one)
  have hw := hz _ ((span_mono 1 hi).trans (span_le _ _))
  exact Path.nearby h.ready (Near.mono
    (Erase.near S e hΔ u hν X.D.test.positive le_rfl h.accurate ha hw he) (h.price i hi))

structure Tagged (X : Layout ν ε q r m) (S : Plan H (volume : Measure (Heights q)))
    (e v : Tag.Gain) (Δ b : ℝ) (n j : ℕ) : Prop where
  ready : Ready X S
  accurate : Degrade.Accurate S r m v.val
  price : ∃ M : ℝ, 1 ≤ M ∧ (∀ w, 1 + ‖Cell.tags q r Δ b n w‖ ≤ M) ∧
    ∀ i ≤ j, v.val*(100^i*M) + Survey.price q r m e.val ≤ target X

theorem tagged (hν : IsFreeBoundaryState betaChi ν) (h : Budget X d e) (Δ b : ℝ) (n j : ℕ) :
    ∃ (U : Finset unitInterval) (P : Plan ↥U (volume : Measure unitInterval)) (v : Tag.Gain),
      Tagged X (P.power (Index q)) e v Δ b n j := by
  let f (w : Word Tag.Bits n) := 1 + ‖Cell.tags q r Δ b n w‖
  obtain ⟨w,_,hw⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  obtain ⟨v,hv⟩ := h.back j (f w)
  obtain ⟨U,P,h₁,h₂,_⟩ := refined hν X v one_pos
  exact ⟨U,P,v,h₁,h₂,f w,le_add_of_nonneg_right (norm_nonneg _),
    fun z => hw z (Finset.mem_univ _),hv⟩

theorem Tagged.near {A : Type} [Fintype A] {P : Sensor (A × Tag.Bits) 0 l}
    (h : Tagged X S e v Δ b n j) (hν : IsFreeBoundaryState betaChi ν) (hΔ : Δ < 3/4)
    (ha : Cell.Aligned q r n) (hh : ∀ k ≤ j, Survey.Tracks ν q r (span n k) Δ b e.val P) :
    ∀ k ≤ j, Near (target X) (row P (project ((markers S hΔ v r n m b).read k) Prod.snd))
      (Draw.grid S ν 0 (combine (span n k) l) r m) := by
  obtain ⟨M,hM,hf,hp⟩ := h.price
  intro k hk
  exact Near.mono (Survey.measured S hΔ v hν X.D.test.positive le_rfl h.accurate
    hM ha hf (hh k hk)) (hp k hk)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Fit
end
