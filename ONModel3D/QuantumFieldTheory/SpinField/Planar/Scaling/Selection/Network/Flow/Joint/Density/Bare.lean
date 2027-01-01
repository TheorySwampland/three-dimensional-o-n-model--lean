module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Load
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Conditions

/-! An Euler identity on unweighted physical families gives the exact
width-dependent response needed by the analytic chart construction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Letter.Period
open Magnetic.Germ (sample specialize)
open Magnetic.Print (scaled)
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing realForm)
open scoped Matrix

variable {κ τ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {N : Tuning κ} {r : ℕ} {F : Frame κ} {o : F.Tables} {V : Family → ℝ}
    (s : F.Solvable τ N r o V)
    (Z I : Fin r → MvPowerSeries (Fin r) ℝ) (X : Family → MvPowerSeries (Fin r) ℝ)
    (M : ℕ) (W : Matrix (Fin r) (Fin r) (Separated.Quotient Z M))

def Unscaled : Prop :=
  ∀ η : Wide, 0 < η.val → η.val < 1/10 →
  ∀ x : (Fin r → ℝ) → Table.Map F.Tone, AnalyticAt ℝ x 0 → x 0 = F.slice o η.width →
  (∀ t, sample Z M (fun z => x z t) = reduce Z M (scaled F X η.val t)) →
  ∀ (n : ℕ) (hn : n ≤ M) (φ : QuotientRing (Fin r) Z M →ₐ[ℝ] RealJet n)
    (ψ : QuotientRing (Fin r) Z (M+1) →ₐ[ℝ] RealJet (n+1)),
    (∀ p, specialize φ p = Jet.project n (specialize ψ p)) →
    let π := (realForm n).val.comp (Separated.evaluate hn φ)
    let ξ := fun j => Jet.dot n (specialize ψ (I j))
    let T := (Separated.along hn φ).mapMatrix W *ᵥ ξ
    ∀ t : F.Tone, Room.Proper F t.val.val → t.val.val.1 ≠ 0 →
      Jet.dot n (specialize ψ (X t.val.val)) = result Z M π T η x s.motor.response t.val.val

variable {s Z I X M W}

theorem Unscaled.bare (h : Unscaled s Z I X M W) : Arc.Bare s Z I X M W := by
  intro η β hη he hb x hx h₀ ht n hn φ ψ hφ t
  have hp : Room.Proper F t.val.val := ⟨t.val.property.1,t.property⟩
  have hw : t.val.val.1 ≠ 0 := by
    intro hw
    have h₁ := t.val.property.2.1
    let _ : IsEmpty (Fin t.val.val.1) := ⟨fun i => (Nat.ne_of_gt (Fin.pos i) hw).elim⟩
    rw [breadth,Volume.diameter_empty] at h₁
    exact one_ne_zero (le_antisymm h₁ zero_le_one)
  have hr := h η hη (he.trans_le hb) x hx h₀ ht n hn φ ψ hφ t hp hw
  let π := (realForm n).val.comp (Separated.evaluate hn φ)
  let T := (Separated.along hn φ).mapMatrix W *ᵥ fun j => Jet.dot n (specialize ψ (I j))
  refine Eq.trans ?_ (flow_row s Z M π T hx h₀ he t).symm
  rw [scaled,← Algebra.smul_def,map_smul,show ∀ (a : ℝ) (z : Jet ℂ (n+1)),
    Jet.dot n (a • z) = a • Jet.dot n z from fun a z =>
      map_smul ((Jet.dot n).restrictScalars ℝ) a z,hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
