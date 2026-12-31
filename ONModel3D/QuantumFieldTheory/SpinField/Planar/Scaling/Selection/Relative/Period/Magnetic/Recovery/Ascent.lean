module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Jet.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Factor

/-! Equality of all cylinder jets at one order lets us compare the
next derivative on each arc. There is no exchange of the induction
order with the size of the tested cylinder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery

open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read)
open MvPowerSeries Module

variable {I ι : Type} {M : ℕ} {F : ι → MvPowerSeries ι ℝ}
    (x y : I → MvPowerSeries ι ℝ)

def At (x y : I → MvPowerSeries ι ℝ) {n : ℕ}
    (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n) : Prop :=
  ∀ t, ψ (read F M (x t)) = ψ (read F M (y t))

def Derivatives (x y : I → MvPowerSeries ι ℝ) (F : ι → MvPowerSeries ι ℝ) (M : ℕ) : Prop :=
  ∀ (n : ℕ), n+1 ≤ M → ∀ ψ : QuotientRing ι F M →ₐ[ℝ] RealJet (n+1),
    At x y ((RealJet.project n).comp ψ) →
    ∀ (t : I) (L : Dual ℝ (Jet ℂ n)),
      L (RealJet.dot n (ψ (read F M (x t)))) = L (RealJet.dot n (ψ (read F M (y t))))

theorem ascent (hz : ∀ i, constantCoeff (F i) = 0)
    (h₀ : ∀ t, constantCoeff (x t) = constantCoeff (y t))
    (hd : Derivatives x y F M) (t : I) :
    Separated.project F M (read F M (x t)) = Separated.project F M (read F M (y t)) := by
  have hr {n : ℕ} (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n) (i) :
      RealJet.residue n (ψ (read F M (x i))) = RealJet.residue n (ψ (read F M (y i))) := by
    rw [Network.Flow.Joint.Arc.residue hz,Network.Flow.Joint.Arc.residue hz,h₀]
  have he (n : ℕ) (hn : n ≤ M) (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n) :
      At x y ψ := by
    induction n with
    | zero =>
      intro i
      rw [← RealJet.zero_order (ψ (read F M (x i))),← RealJet.zero_order (ψ (read F M (y i))),hr]
    | succ n ih =>
      intro i
      apply sub_eq_zero.mp
      apply RealJet.separate
      · rw [map_sub,hr,sub_self]
      rw [map_sub,← Module.forall_dual_apply_eq_zero_iff ℝ]
      intro L
      rw [map_sub,hd n hn ψ (ih ((Nat.le_succ n).trans hn) _) i L,sub_self]
  exact Separated.ext fun n hn ψ => he n hn ψ t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery
end
