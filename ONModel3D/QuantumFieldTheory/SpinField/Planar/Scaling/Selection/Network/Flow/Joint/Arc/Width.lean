module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Induct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Tabulate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Loss

/-! At order n + 1 use an order n table at half the width.
The response is evaluated before choosing any detector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc

open Letter.Period
open Magnetic.Germ (specialize sample)
open Magnetic.Print (scaled)
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open MvPowerSeries Module
open scoped Matrix

variable {κ τ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {N : Tuning κ} {r : ℕ} {F : Frame κ} {o : F.Tables} {V : Family → ℝ}
    (s : F.Solvable τ N r o V)
    {Z I : Fin r → MvPowerSeries (Fin r) ℝ} {X : Family → MvPowerSeries (Fin r) ℝ}

def Bare (s : F.Solvable τ N r o V) (Z I : Fin r → MvPowerSeries (Fin r) ℝ)
    (X : Family → MvPowerSeries (Fin r) ℝ) (M : ℕ)
    (W : Matrix (Fin r) (Fin r) (Separated.Quotient Z M)) : Prop :=
  ∀ (η β : Wide), 0 < η.val → η.val < β.val → β.val ≤ 1/10 →
  ∀ x : (Fin r → ℝ) → Table.Map F.Tone, AnalyticAt ℝ x 0 → x 0 = F.slice o η.width →
  (∀ t, sample Z M (fun z => x z t) = reduce Z M (scaled F X η.val t)) →
  ∀ (n : ℕ) (hn : n ≤ M) (φ : QuotientRing (Fin r) Z M →ₐ[ℝ] RealJet n)
    (ψ : QuotientRing (Fin r) Z (M+1) →ₐ[ℝ] RealJet (n+1)),
    (∀ p, specialize φ p = Jet.project n (specialize ψ p)) →
    ∀ t, Jet.dot n (specialize ψ (scaled F X β.val t)) =
      ∑ i, Separated.along hn φ
        (sample Z M (fun z => s.flow η.val β.val (x z) (Pi.single i 1) t)) *
          (((Separated.along hn φ).mapMatrix W) *ᵥ fun j => Jet.dot n (specialize ψ (I j))) i

theorem flow_analytic {η β : Wide} (he : η.val < β.val) :
    AnalyticAt ℝ (s.flow η.val β.val) (F.slice o η.width) := by
  obtain ⟨_,_,R,_,hR,_⟩ := s.exists_response
  obtain ⟨q,hq,_⟩ := (R.bound η.val β.val η.nonneg he β.le_one).1
  rw [← hR]
  exact ⟨q,_,hq⟩

variable (hz : ∀ i, constantCoeff (Z i) = 0)
    (hX : ∀ (v : Wide) i, constantCoeff (scaled F X v.val i) = F.slice o v.width i)
    (hd : ∀ M, ∃ W, Bare s Z I X M W)

abbrev Narrow := {v : Wide // 0 < v.val ∧ v.val ≤ 1/10}

include hz hX hd in
theorem available (M : ℕ) : Tabulated Z M F X := by
  let Y (v : Narrow) := scaled F X v.val.val
  let p (v : Narrow) := F.slice o v.val.width
  have hy : ∀ v i, constantCoeff (Y v i) = p v i := fun v => hX v.val
  have ht (n : ℕ) (h : ∀ v, Realized Z n (Y v) (p v)) (v : Narrow) :
      MeasuredDot Z (Y v) n := by
    intro ψ μ
    have hp := half_pos v.property.1
    have hlt := half_lt_self v.property.1
    let u : Narrow := ⟨⟨_,hp.le,hlt.le.trans v.val.le_one⟩,hp,hlt.le.trans v.property.2⟩
    obtain ⟨x,hx,h₀,hs⟩ := h u
    obtain ⟨φ,hφ⟩ := lower hz le_rfl ψ
    obtain ⟨W,hw⟩ := hd n
    have he := hw u.val v.val hp hlt v.property.2 x hx h₀ hs n le_rfl φ ψ hφ
    let g := ((Separated.along le_rfl φ).mapMatrix W) *ᵥ fun j => Jet.dot n (specialize ψ (I j))
    let L (i : Fin r) (z : Fin r → ℝ) := s.flow u.val.val v.val.val (x z) (Pi.single i 1)
    have hl (i) : AnalyticAt ℝ (L i) 0 :=
      analytic_apply ((flow_analytic s (η := u.val) (β := v.val) hlt).comp_of_eq hx h₀) analyticAt_const
    obtain ⟨y,h⟩ := tested (ψ := φ) hl g μ
    exact ⟨y,fun t => (h t).trans (congrArg μ (he t).symm)⟩
  intro v hv hv'
  exact tabulated hz (hX v) (fun n _ => all_dot hz hy ht n ⟨v,hv,hv'⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc
end
