module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Contact.Partial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Link.Endpoint


/-! Apply the shared Abel representative to the same stationary sheet. Only the testing jet is multiplied by the extra opening factor. -/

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
open Link.Sheet (layer)

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {Z : ι → MvPowerSeries ι ℝ} {M : ℕ} {hn : n ≤ M}
    {ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n}
    {o : F.Tables} {y : (ι → ℝ) → Table.Map F.Tone}
    (T : Link.Sheet hn ψ h o y)

theorem retains (r : Rule F (Full.printed ψ η o y) H D) (d : Jet ℂ n) {s : ℝ} (he : Jet.constant ℂ n d = (s:ℂ)) (hs : |s| < γ)
    (Y : Values n (Mass F u)) (w : Mass F u) (c : ℕ → Jet ℂ n) :
    ∃ z : Values n (Mass F u), ∀ O, Exterior F u O → ∀ b',
      Tendsto (fun m => pair (T.probes O) (layer h d 1
        ((∑ j ∈ Finset.range m, layer h d j Y) - Power.pure (c m) w))) atTop (𝓝 b') →
      pair (T.probes O) z = b' := by
  obtain ⟨z,hz⟩ := T.contact he hs Y w c
  refine ⟨layer h d 1 z,fun O hO b' hb => ?_⟩
  have hc := Full.chart hn ψ h.fit.one h.upper η o T.analytic
  have hr := Aperture.small_unit h
  have hp (X : Values n (Mass F u)) : pair (T.probes O) (layer h d 1 X) =
      d^1 * pair (T.probes (out F 1 O)) X := by
    exact layer_read h hc r hO hr d X
  refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff ℝ _).mp fun l => ?_)
  rw [map_sub,sub_eq_zero,hp]
  let l' := l.comp (LinearMap.mulLeft ℝ (d^1))
  refine hz _ (out_remote hO hr) l' _ ?_
  refine ((l.toContinuousLinearMap.continuous.tendsto b').comp hb).congr fun m => ?_
  rw [Function.comp_apply,hp]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Contact
end
