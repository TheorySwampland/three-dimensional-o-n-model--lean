module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Link.Charge


/-! Read both template rows and the two radial propagation
laws in the same coordinate system. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Link

open Network Network.Flow Module Finset
open Flow.Slot (Room Mass price point)
open Flow.Mark (Book Space gram panel)
open Flow.Mark.Book (Remote)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open MvPowerSeries
open QFTInfra.Foundation (Point)
open scoped Topology Classical

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {F : Network.Flow.Frame κ} {q γ : ℝ} {η : Wide}
    {n M : ℕ} {Z : ι → MvPowerSeries ι ℝ}
    {hn : n ≤ M} {ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n}
    {o : F.Tables} {y : (ι → ℝ) → Table.Map F.Tone}


local notation "Q" => Flow.Slot.Local F q
local notation "E" => Values n (Mass F q)


variable {h : Room F q η γ} (S : Sheet hn ψ h o y)

namespace Sheet

variable {I : Type} [Fintype I] (e : Basis I ℝ (κ → (Jet ℂ n)))

def low (j : Fin F.ends.count) : Q := ⟨F.lowWord j,S.placement.localWord j⟩

theorem low_state (j : Fin F.ends.count) : S.active (S.low j) = Mark.word (Jet ℂ n) (F.lowWord j) := by
  have he : count (S.low j).val.2 = 0 := Finset.sum_eq_zero fun i _ => F.lowWord_plain j i
  rw [active,he,pow_zero,one_smul]
  exact S.book.plain S.form S.dual h.fit (S.placement.localWord j).1 (F.lowWord_plain j)

def right (e : Basis I ℝ (κ → Jet ℂ n)) (i : I) (j : Fin F.ends.count) : (Jet ℂ n) :=
  ∑ k, e i k * algebraMap ℝ (Jet ℂ n) (F.ends.right k j)

theorem high_row (i : κ) (z : Space (Jet ℂ n)) :
    S.chain.G z i = ∑ j, F.ends.left i j • S.reading (S.high j) z := by
  change Network.Flow.Mark.row F S.form i z = _
  rw [Network.Flow.Mark.row,LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by
    have hh : count (S.high j).word.2 = 0 := Finset.sum_eq_zero fun k _ =>
      F.topWord_plain j _ k
    rw [reading,hh,pow_zero,map_one,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,one_mul]
    exact (Algebra.smul_def _ _).symm

omit [Fintype I] in
theorem low_row (i : I) :
    S.chain.F (e i) = ∑ j, right (n := n) (F := F) e i j • S.active (S.low j) := by
  change Mark.fill (Mark.column F (Jet ℂ n)) (e i) = _
  simp only [Mark.fill_apply,Mark.column,Finset.smul_sum,right,Finset.sum_smul,
    S.low_state]
  rw [sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  exact smul_smul (e i j) (algebraMap ℝ (Jet ℂ n) (F.ends.right j l))
    (Mark.word (Jet ℂ n) (F.lowWord l))

variable (c : (Jet ℂ n)) {t : ℝ}

def template (hc : Jet.constant ℂ n c = (t:ℂ)) (ht : |t| < 1) :
    Radial.Template S.Outside e (S.chain.weighted (γ • c)) c (priceAt F q η)
      S.paid (zoom h) F.ends.count where
  state := S.active
  table := S.table
  view := S.reading
  inner := S.low
  outer := S.high
  right := right (n := n) (F := F) e
  left := F.ends.left
  high := S.high_row
  low := S.low_row e
  weight _ := (Flow.Slot.price_pos _ _ _).ne'
  pull_arm := S.paid_pull
  pull_shrink := zoom_pull h
  fast := Radial.fast_graded S.paid_decay hc ht
  raw O z k := by
    rw [raw_pure,table,point_read h S.analytic,S.raw,Mark.Chain.read,Mark.Chain.read,
      Mark.Chain.weighted_power,map_smul,smul_eq_mul,mul_comm]
  mark O z k := S.paid_read c k z O

end Sheet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Link
end
