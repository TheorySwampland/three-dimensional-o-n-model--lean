module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Velocity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Arc.Algebra.Basic

/-! Multiply the dot formula by the arc parameter. Projection
kills exactly the ambiguous highest coefficient of each lifted
velocity. The resulting Euler equation stays at the original
stationary cutoff. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc

open Letter.Period
open Magnetic.Germ (specialize)
open Separated (along)
open Measured (euler)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open MvPowerSeries

variable {ι : Type} [Fintype ι] {Z : ι → MvPowerSeries ι ℝ} {M n : ℕ}

theorem zero_euler (x : RealJet 0) : euler 0 x.val = 0 := by
  have h : algebraMap ℝ (Jet ℂ 0) (RealJet.residue 0 x) = x.val :=
    congrArg Subtype.val (RealJet.zero_order x)
  exact h ▸ Separated.Arc.euler_real (n := 0) (RealJet.residue 0 x)

theorem euler_sum (c d : ι → Jet ℂ (n+1)) (x : Jet ℂ (n+1))
    (h : Jet.dot n x = ∑ i, Jet.project n (c i) * Jet.dot n (d i)) :
    euler (n+1) x = ∑ i, c i * euler (n+1) (d i) := by
  choose z hz using fun i => Jet.project_surjective n (Jet.dot n (d i))
  have he := Selection.Return.Local.Response.euler_dot x (∑ i, c i * z i)
    (by simp only [map_sum,map_mul,hz,h])
  rw [he,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Selection.Return.Local.Response.euler_dot (d i) _ (hz i),mul_left_comm]

theorem euler_of_dot (hz : ∀ i, constantCoeff (Z i) = 0)
    (x : MvPowerSeries ι ℝ) (c : ι → Separated.Quotient Z M)
    (d : ι → MvPowerSeries ι ℝ)
    (h : ∀ (n : ℕ) (hn : n ≤ M) (φ : QuotientRing ι Z M →ₐ[ℝ] RealJet n)
      (ψ : QuotientRing ι Z (M+1) →ₐ[ℝ] RealJet (n+1)),
      (∀ p, specialize φ p = Jet.project n (specialize ψ p)) →
      Jet.dot n (specialize ψ x) = ∑ i, along hn φ (c i) * Jet.dot n (specialize ψ (d i)))
    (hn : n ≤ M) (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n) :
    euler n (specialize ψ x) = ∑ i, along hn ψ (c i) * euler n (specialize ψ (d i)) := by
  cases n with
  | zero =>
    have h₀ (p) : euler 0 (specialize ψ p) = 0 := zero_euler _
    simp only [h₀,mul_zero,Finset.sum_const_zero]
  | succ n =>
    obtain ⟨θ,hθ⟩ := reindex hz (Nat.succ_le_succ ((Nat.le_succ n).trans hn)) hn ψ
    let φ := (RealJet.project n).comp ψ
    have hh := h n ((Nat.le_succ n).trans hn) φ θ (fun p => by rw [hθ]; rfl)
    simp only [hθ] at hh
    refine euler_sum (fun i => along hn ψ (c i)) (fun i => specialize ψ (d i)) _ (hh.trans ?_)
    refine Finset.sum_congr rfl fun i _ => congrArg (· * Jet.dot n (specialize ψ (d i))) ?_
    obtain ⟨q,hq⟩ := Separated.project_surjective Z M (c i)
    rw [← hq]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc
