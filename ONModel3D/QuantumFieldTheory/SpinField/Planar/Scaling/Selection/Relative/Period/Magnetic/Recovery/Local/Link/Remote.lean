module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Window.Shrink

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Link.Sheet


/-! An exterior observation with its socket. Tuning the outer
word or opening its marks does not change the inner representation. -/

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

local notation "J" => Jet ℂ n
local notation "Q" => Flow.Slot.Local F q
local notation "E" => Values n (Mass F q)


variable {h : Room F q η γ} (S : Sheet hn ψ h o y)

namespace Sheet

structure Outside where
  word : Family
  remote : Remote F word
  form : Space J →ₗ[J] J
  socket : S.book.Socket S.form S.dual (F := F) word form

def outside (O : Family) (hO : Remote F O) : S.Outside where
  word := O
  remote := hO
  form := (S.book.socket S.form S.dual h S.placement hO).choose
  socket := (S.book.socket S.form S.dual h S.placement hO).choose_spec.2

def high (i : Fin F.ends.count) : S.Outside where
  word := F.topWord i Network.Flow.Frame.unit.2
  remote := Mark.Book.top_remote h.fit S.placement i
  form := Mark.view S.form (F.topWord i Network.Flow.Frame.unit.2)
  socket := S.book.socket_plain S.form S.dual h.fit
    (Mark.Book.top_remote h.fit S.placement i) (F.topWord_plain _ _)

def state (w : Q) := S.book.localState S.form S.dual F q w

def chain := panel F S.form S.dual S.inverse

def table (O : S.Outside) := exteriorTest hn ψ h.fit.one h.upper η o y O.word

theorem shrunk (O : S.Outside) (w : Q) (k : ℕ) :
    (S.rate⁻¹)^count (join O.word (Initial.Window.reduced h k w).val).2 •
      (trace hn ψ).diagram o η y (join O.word (Initial.Window.reduced h k w).val) =
      S.chain.read O.form (S.state w) k := by
  let v := Initial.Window.reduced h k w
  have he := S.book.state_eq S.form S.dual S.printed (O.remote.join h.fit h.upper v.property)
    (Flow.Slot.tuned_join F O.remote.tuned v.property.2.1)
  rw [S.book.socket_read S.form S.dual h.fit h.upper O.remote v.property O.socket] at he
  have hs := S.book.shrink S.dual h.fit S.dilates w.property.1 k
  rw [← Mark.Book.scale_lens] at hs
  exact he.trans (congrArg O.form hs)

theorem marked (O : S.Outside) (w : Q) (k : ℕ) :
    (S.rate⁻¹)^count (join O.word (Flow.Slot.armLabel h.fit h.upper h.lower k w).val).2 •
      (trace hn ψ).diagram o η y (join O.word
      (Flow.Slot.armLabel h.fit h.upper h.lower k w).val) =
      O.form (S.chain.marked k (S.state w)) :=
  Mark.Book.pairing S.eq S.inverse S.dilates h S.printed O.remote O.socket w (k+1)

end Sheet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Link
end
