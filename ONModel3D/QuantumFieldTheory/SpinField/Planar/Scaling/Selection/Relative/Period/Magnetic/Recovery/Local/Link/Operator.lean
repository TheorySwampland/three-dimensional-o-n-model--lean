module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Link.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Exterior


/-! Recover the actual unmarked dilation. The normalization of the operator cancels the auxiliary radius. -/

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


variable {d : (Jet ℂ n)} {t : ℝ}
    (hd : Jet.constant ℂ n d = (t:ℂ)) (ht : |t| < γ)

def probes (_ : Sheet hn ψ h o y) : Probes n F q := exteriorRead hn ψ h.fit.one h.upper η o y

def operator (hd : Jet.constant ℂ n d = (t:ℂ)) (ht : |t| < γ) :=
  (S.template (Module.finBasis ℝ (κ → (Jet ℂ n))) (γ⁻¹ • d)
    (t := γ⁻¹ * t) (by
      rw [show Jet.constant ℂ n (γ⁻¹ • d) = γ⁻¹ • Jet.constant ℂ n d from
        LinearMap.map_smul_of_tower (Jet.constant ℂ n).toLinearMap γ⁻¹ d,
        hd,Complex.real_smul,Complex.ofReal_mul])
    (by
      rw [abs_mul,abs_of_pos (inv_pos.mpr h.radius),inv_mul_lt_iff₀ h.radius,mul_one]
      exact ht)).panel.operator

theorem free (x : E) :
    x ∈ (S.operator hd ht).free ↔ ∀ O, Remote F O → pair (S.probes O) x = 0 := by
  unfold operator
  rw [Radial.Panel.free]
  constructor
  · intro hx O ho
    have he : Local.read x (exteriorTest hn ψ h.fit.one h.upper η o y O) = 0 :=
      hx (S.outside O ho)
    rw [read_exterior hn ψ h.fit.one h.upper η o S.analytic] at he
    exact he
  intro hx O
  change Local.read x (exteriorTest hn ψ h.fit.one h.upper η o y O.word) = _
  rw [read_exterior hn ψ h.fit.one h.upper η o S.analytic]
  exact hx O.word O.remote

theorem external (O : Family) (ho : Remote F O) (L : Dual ℝ (Jet ℂ n)) :
    probe (S.probes O) L ∈ (S.operator hd ht).external := by
  apply (S.operator hd ht).mem_external.mpr
  intro x hx
  rw [probe_apply,(S.free hd ht x).mp hx O ho,map_zero]

theorem shrink (k : ℕ) :
    (S.operator hd ht).shrink k = Radial.graded d k (Initial.Window.shrink h k) := by
  change Radial.graded (γ⁻¹ • d) k (zoom h k) = _
  refine ContinuousLinearMap.ext fun x => expand_ext fun f => ?_
  rw [Radial.graded,Radial.graded,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    Power.evaluate_pow,Power.evaluate_pow,smul_pow]
  have he : Power.diagonal n (zoom h k) x =
      γ^k • Power.diagonal n (Initial.Window.shrink h k) x := rfl
  rw [he]
  have hs (w : E) : evaluate (γ^k • w) f = γ^k • evaluate w f := by
    simp only [evaluate,Pi.smul_apply,map_smul,smul_eq_mul,Finset.smul_sum,smul_smul]
  rw [hs,smul_mul_assoc,mul_smul_comm,smul_smul,inv_pow,
    inv_mul_cancel₀ (pow_ne_zero _ h.radius.ne'),one_smul]

end Sheet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Link
end
