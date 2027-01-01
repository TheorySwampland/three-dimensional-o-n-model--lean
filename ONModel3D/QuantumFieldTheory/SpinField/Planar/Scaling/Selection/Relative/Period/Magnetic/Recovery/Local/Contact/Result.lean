module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Contact.Recover


/-! A finite local graph represents the magnetic derivative in the complete letter cube, including its bounded part and the reference subtraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Contact

open Network Network.Flow MeasureTheory Set Filter
open Flow.Slot (Mass point scale Room)
open Placement (Layout)
open Critical (Spacing)
open UniqueCFT.Rigidity.Arc (Jet)
open QFTInfra.Foundation (Point radius)
open Current.Multiple (norm_le_radius radius_le_norm)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {q u v γ : ℝ} {η : Wide} {k : ℕ}
    {S : Set (Point 2)}


open Module
open Selection.Return.Local.Response
open Power (shift)
open Word (Rule Data Charged Recognizes attach leg)
open Mark.Book (Remote)
attribute [local instance] jetGroup jetSpace jetComplete

variable {n : ℕ} {P : Family → Jet ℂ n} {H : Family → Jet ℂ (n+1)} {D : Data n}
    {P₀ : Probes n F q} {P₁ : Probes n F u} {d : Jet ℂ n}
    {X : Values n (Mass F q)}
    (a : Aperture F q v u k)
    (h₀ : Room F q η γ) (b₀ : Flow.Slot.Placement F q)
    (h : Room F u η γ) (b : Flow.Slot.Placement F u)
    (p : Full.Chart η P₀ P) (p' : Full.Chart η P₁ P)
    (r : Rule F P H D) (hd : Charged F P D d) (hv : Recognizes P₀ D X)
    {O : Family} (ho : Exterior F u O) (hp : Plain O)


variable (i : Fin 2)
local notation "W" => attach O i F.ends.unit


open MvPowerSeries
open UniqueCFT.Rigidity.Arc (QuotientRing RealJet)

def Reads (F : Network.Flow.Frame κ) (v : ℝ) (P : Family → Jet ℂ n)
    (P₁ : Probes n F u) (D : Data n) (i : Fin 2) (Y : Values n (Mass F u)) : Prop :=
  ∀ O, Exterior F u O → Plain O →
    Tendsto (D.cost P (attach O i F.ends.unit) 1 (cube v)) (𝓝[>] 0) (𝓝 (pair (P₁ O) Y))

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {Z : ι → MvPowerSeries ι ℝ} {M : ℕ} {hn : n ≤ M}
    {ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n}
    {o : F.Tables} {y : (ι → ℝ) → Table.Map F.Tone}
    (T : Link.Sheet hn ψ h o y)
    (hc : Full.Chart η P₀ (Full.printed ψ η o y))
    (hr : Rule F (Full.printed ψ η o y) H D)
    (hh : Charged F (Full.printed ψ η o y) D d)

include a h₀ b₀ h b hc hr hh hv in
theorem represented (hγ : γ = F.ratio.val^3) :
    ∃ z, Reads F v (Full.printed ψ η o y) T.probes D i z := by
  obtain ⟨t,ht,hs⟩ := hh.small
  rw [← hγ] at hs
  obtain ⟨z,hz⟩ := retains h T hr d ht hs (first a h₀ b₀ i d X)
    (point η (h.centerLeg b i)) (counter F v D)
  have hp : Full.Chart η T.probes (Full.printed ψ η o y) := Full.chart hn ψ h.fit.one h.upper η o T.analytic
  refine ⟨remainder a h₀ b₀ i d X + z,fun O ho hO => ?_⟩
  have hu := a.positive.trans a.inner
  obtain ⟨w,hw⟩ := finite h b hr ho hO i hu a.outer
  have he := hz O ho w ((hw.comp (time_limit F hu)).congr fun m =>
    (evaluated a h₀ b₀ h b hc hp hr hh hv ho hO i m).symm)
  rw [pair_add,he,bounded_read a h₀ b₀ hc hp hr hh hv ho hO]
  exact tends h b hr ho hO i hu a.outer hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Contact
end
