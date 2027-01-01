module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Echo.Start
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Level.Pairs


/-! A physical initial column with exact total and signed symmetry. It uses the common vacuum integral and the two actual magnetic legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Bridge

open Network Network.Flow Finset Filter
open Flow.Slot (Mass Room)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open MvPowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Report (Step)
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter
open Restart.Symmetry (Group3 Signed bits)
open scoped Classical Topology

variable {κ A : Type} [Fintype A] [Nonempty A]
    {F : Network.Flow.Frame κ} {q v u s b γ : ℝ} {η : Wide} {n : ℕ}
    {a : Critical.Spacing} {H : Family → Jet ℂ (n+1)}
    {D : Word.Data n} {P : Family → Jet ℂ n} {Q : Probes n F u}
    (ρ : Group3 →* Equiv.Perm A)

structure Initial (ρ : Group3 →* Equiv.Perm A) (v : ℝ) (P : Family → Jet ℂ n)
    (Q : Probes n F u) (D : Word.Data n) (η : Wide)
    (X : A → Mass F q) (T : Values n (Mass F u)) (E : Values n (A → Mass F u)) : Prop where
  total : Full.Center.sum E = T
  fixed : ∀ j, Color.Coherent ρ (E j)
  paired : ∀ c, (X c,letter E c) ∈ Echo.space v P Q D η

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {Z : ι → MvPowerSeries ι ℝ} {M : ℕ} {hn : n ≤ M}
    {ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n}
    {o : F.Tables} {y : (ι → ℝ) → Table.Map F.Tone}
    (h : Seed.Aperture F q v u s b a)
    (h₀ : Room F q η γ) (b₀ : Flow.Slot.Placement F q) (h₁ : Room F u η γ)
    (S : Link.Sheet hn ψ h₁ o y)
    (c Δ : ℝ) {V : Values n (Mass F q)} {d : Jet ℂ n}

local notation "R" => Full.printed ψ η o y
local notation "Q₀" => exteriorRead hn ψ h₀.fit.one h₀.upper η o y

theorem supply (hr : Word.Rule F R H D)
    (hd : Word.Charged F R D d) (hs : Color.SignedCost F R D)
    (hV : Word.Recognizes Q₀ D V) (hf : ∀ g, Color.act g V = V)
    (hγ : γ = F.ratio.val^3) :
    ∃ E, Initial (bits ρ) v R S.probes D η (Start.initial h₀ b₀ c Δ)
      (h.margin.total η h₀.fit.one h₀.upper V) E := by
  obtain ⟨k,hk⟩ := Contact.choose F h.margin.positive h.margin.inner h.margin.outer h₁.upper
  have p := Full.chart hn ψ h₀.fit.one h₀.upper η o S.analytic
  have p' : Full.Chart η S.probes R := Full.chart hn ψ h₁.fit.one h₁.upper η o S.analytic
  have he (i : Fin 2) : ∃ Y, Contact.Reads F v R S.probes D i Y :=
    Contact.represented hk h₀ b₀ h₁ S.placement hV i S p hr hd hγ
  choose Y hY using he
  let T := h.margin.total η h₀.fit.one h₀.upper V
  have ht (g : Signed (Fin 2)) : Color.act g T = T :=
    Color.total_fixed g η h₀.fit.one h₀.upper (hf g) h.margin
  refine ⟨Color.initial c Δ T Y,Color.initial_sum Y c Δ T,Color.initial_coherent Y ρ c Δ T ht,?_⟩
  exact Echo.start h₀ b₀ Y T c Δ (Echo.blank p p' hr h₀.fit.one h₀.upper h.margin V h.blank hV)
    (Color.reads_project h₁ S.placement p' S.signed hs Y hY)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Bridge
end
