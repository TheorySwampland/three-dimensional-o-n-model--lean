module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Speed

/-! Cancel the common Euler parameter in the truncated ring. Only the coefficient above the desired order can be lost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Probe

open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Selection.Return.Local.Response (euler_dot project_parameter)
open Letter.Period
open Letter.Period.Magnetic.Germ (specialize)
open Network.Flow.Joint.Change (array array_read)
open Network.Flow.Joint.Arc (backward detector)
open Measured (euler)
open MvPowerSeries
open scoped Classical Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {n M : ℕ} {Z : ι → MvPowerSeries ι ℝ}

omit [DecidableEq ι] in
theorem cancel {a b x y : ι → Jet ℂ (n+1)}
    (h : ∑ i, a i * euler (n+1) (x i) = ∑ i, b i * euler (n+1) (y i)) :
    ∑ i, Jet.project n (a i) * Jet.dot n (x i) =
    ∑ i, Jet.project n (b i) * Jet.dot n (y i) := by
  choose u hu using fun i => Jet.project_surjective n (Jet.dot n (x i))
  choose v hv using fun i => Jet.project_surjective n (Jet.dot n (y i))
  have h₁ (q z : ι → Jet ℂ (n+1)) :
      Jet.t ℂ (n+1) * (∑ i, q i * z i) = ∑ i, q i * (Jet.t ℂ (n+1) * z i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm ..
  have h₂ : Jet.t ℂ (n+1) * ((∑ i, a i * u i) - (∑ i, b i * v i)) = 0 := by
    rw [mul_sub,h₁,h₁,sub_eq_zero]
    simpa only [fun i => euler_dot (x i) (u i) (hu i),
      fun i => euler_dot (y i) (v i) (hv i)] using h
  simpa only [map_sub,map_sum,map_mul,hu,hv,sub_eq_zero] using project_parameter h₂

omit [Fintype ι] [DecidableEq ι] in
theorem projected (hn : n+1 ≤ M) (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet (n+1))
    (x : Separated.Quotient Z M) :
    Jet.project n (Separated.along hn ψ x) =
      Separated.along ((Nat.le_succ n).trans hn) ((RealJet.project n).comp ψ) x := by
  obtain ⟨q,rfl⟩ := Separated.project_surjective Z M x
  rfl

theorem cancel_matrix (hn : n+1 ≤ M) (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet (n+1))
    {A B : Matrix ι ι (Separated.Quotient Z M)} {x y : ι → Jet ℂ (n+1)}
    (h : (Separated.along hn ψ).mapMatrix A *ᵥ (fun i => euler (n+1) (x i)) =
      (Separated.along hn ψ).mapMatrix B *ᵥ (fun i => euler (n+1) (y i))) :
    let φ := (RealJet.project n).comp ψ
    let r := Separated.along ((Nat.le_succ n).trans hn) φ
    r.mapMatrix A *ᵥ (fun i => Jet.dot n (x i)) = r.mapMatrix B *ᵥ (fun i => Jet.dot n (y i)) := by
  intro φ r
  funext i
  have he := cancel (a := fun j => Separated.along hn ψ (A i j))
    (b := fun j => Separated.along hn ψ (B i j)) (x := x) (y := y) (congrFun h i)
  simp only [projected hn ψ] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Probe
end
