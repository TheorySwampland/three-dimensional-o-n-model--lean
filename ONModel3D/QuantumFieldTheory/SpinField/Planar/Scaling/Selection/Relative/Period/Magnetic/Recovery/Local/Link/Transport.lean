module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Link.Sheet


/-! Transport a radial sheet to the higher-price realization of
the same frame. The template data and the physical character stay
unchanged. -/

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


variable {h : Room F q η γ} {G : Network.Flow.Frame κ}
    {b : Book κ} {D : Module.End (Jet ℂ n) (κ → (Jet ℂ n))} {L : Space (Jet ℂ n) →ₗ[(Jet ℂ n)] (Jet ℂ n)}
    {v : ℝ} {H : Room G v η γ} {P : G.Tables} {z : (ι → ℝ) → Table.Map G.Tone}

structure Same (F G : Network.Flow.Frame κ) : Prop where
  period : F.period = G.period
  long : F.long = G.long
  protect : F.protect = G.protect
  ends : F.ends = G.ends

theorem Same.gram (e : Same F G) (L : Space (Jet ℂ n) →ₗ[(Jet ℂ n)] (Jet ℂ n)) :
    Mark.gram F L = Mark.gram G L := by
  cases F
  cases G
  obtain ⟨_,_,_,he⟩ := e
  dsimp only at he
  subst_vars
  rfl

omit [Fintype κ] in
theorem Same.ratio (e : Same F G) : F.ratio = G.ratio := by
  apply Subtype.ext
  change F.period^F.long = G.period^G.long
  rw [e.period,e.long]

theorem Same.printed {r : Family → (Jet ℂ n)} (e : Same F G)
    (hp : b.Printed L D F r) : b.Printed L D G r := by
  cases F
  cases G
  obtain ⟨h₁,h₂,h₃,h₄⟩ := e
  dsimp only at h₁ h₂ h₃ h₄
  subst_vars
  exact hp

def Sheet.transport (S : Sheet hn ψ h o y) (e : Same F G)
    (H : Room G v η γ) (p : Flow.Slot.Placement G v)
    (a : ℝ) (ha : 1 ≤ a) (hz : AnalyticAt ℝ z 0)
    (he : ∀ w, (a⁻¹)^count w.2 • (trace hn ψ).diagram P η z w =
      (trace hn ψ).diagram o η y w) : Sheet hn ψ H P z where
  book := S.book
  eq := e.ends.symm.trans S.eq
  form := S.form
  dual := S.dual
  inverse u := by rw [← e.gram]; exact S.inverse u
  similar := S.similar
  keeps := S.keeps
  stable := S.stable
  factor := S.factor
  dilates := by rw [← e.ratio]; exact S.dilates
  rate := S.rate * a
  strong := one_le_mul_of_one_le_of_one_le S.strong ha
  printed := by
    intro w hw ht
    dsimp only
    rw [mul_inv,mul_pow,mul_smul,he]
    exact e.printed S.printed w hw ht
  analytic := hz
  placement := p

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Link
end
