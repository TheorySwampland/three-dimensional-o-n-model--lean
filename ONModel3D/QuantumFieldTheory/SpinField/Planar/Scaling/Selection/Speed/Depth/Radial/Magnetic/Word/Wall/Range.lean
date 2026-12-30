module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wall.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wall.Window

/-! Simultaneous predictions for all marked chains in the retained
range, with one terminal cost independent of chain length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wall

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Network
open Uniqueness.Rank.Radial.Wall.Read (space)
open Network.Eliminate (low step)
open Network.Eliminate.Wall (Test Outer row)
open scoped Topology Ring
open Meet.Weight (actual)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {R : Spacing} {U : Set (FieldLaw 2)}
    {l : Filter ℕ} {w J : ℕ → ℝ} {s₀ ℓ : ℝ}
    {Δ A C b d : ℝ} {B : ℕ} {κ : Type} [Fintype κ]
    [FiniteDimensional ℝ (low Q Δ d)] {e : OrthonormalBasis κ ℝ (low Q Δ d)}
    {F : ∀ i, κ → Test i} {G : ℕ → κ → Outer}

theorem chains (hw : Meet.PositiveScale l w) (hc : Common l w J)
    (hl : l ≤ atTop) (hℓ : 0 < ℓ) (hB : 1 ≤ B) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hU : ∀ᶠ n in l, cell ν S p U s₀ ℓ n)
    (hE : ∀ᶠ i in atTop, law ν S (probeUnit ν S p) (Eliminate.sampleMesh R i) ∈ U →
      Height.Effective e ν A C b B i (F i) (G i)) (L : ℝ) :
    ∀ᶠ n in l, ∀ ρ : ℝ, Real.exp (-(L * actual w J n)) ≤ ρ →
    ∀ k : ℕ, (B:ℝ)^k * ρ ≤ Real.exp (L * actual w J n) →
      let i := radius R (time s₀ ℓ n) ρ
      (∀ j ≤ k, Height.Effective e ν A C b B (B^j*i) (F (B^j*i)) (G (B^j*i))) ∧
      ∀ q : ℝ, (B:ℝ)^(-b) ≤ q → ∀ X : Test i,
        prediction (packet e F G (ν := ν) hB X k).val (B^k*i) ≤
          ((1+2*(2*C+1)*A)/q) * q^(k+1) * prediction X.val i := by
  filter_upwards [wall_window hw hc hl hℓ hB hU hE L] with n hn ρ hρ k hk i
  have h (j : ℕ) (hj : j ≤ k) : Height.Effective e ν A C b B (B^j*i) (F (B^j*i)) (G (B^j*i)) :=
    hn ρ hρ j ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (Nat.one_le_cast.mpr hB) hj)
      ((Real.exp_pos _).le.trans hρ)).trans hk)
  exact ⟨h,fun _ hq X => packet_price e F G hA hC hB hq X k h⟩

theorem visit_chains (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    {H : ℝ → ℝ} {β : ℝ} (hℓ : 0 < ℓ) (hβ : 0 < β) (hH : Envelope H ℓ)
    (hv : ∀ i, Bound H β (measurement ν S p i ∘ spacing))
    (hw : Meet.PositiveScale (Depth.visit ν S p Q s₀ ℓ) w)
    (hc : Common (Depth.visit ν S p Q s₀ ℓ) w J)
    (hB : 1 ≤ B) (hA : 0 ≤ A) (hC : 0 ≤ C) (hU : U ∈ 𝓝 Q)
    (hE : ∀ᶠ i in atTop, law ν S (probeUnit ν S p) (Eliminate.sampleMesh R i) ∈ U →
      Height.Effective e ν A C b B i (F i) (G i)) (L : ℝ) :
    ∀ᶠ n in Depth.visit ν S p Q s₀ ℓ, ∀ ρ : ℝ, Real.exp (-(L * actual w J n)) ≤ ρ →
    ∀ k : ℕ, (B:ℝ)^k * ρ ≤ Real.exp (L * actual w J n) →
      let i := radius R (time s₀ ℓ n) ρ
      (∀ j ≤ k, Height.Effective e ν A C b B (B^j*i) (F (B^j*i)) (G (B^j*i))) ∧
      ∀ q : ℝ, (B:ℝ)^(-b) ≤ q → ∀ X : Test i,
        prediction (packet e F G (ν := ν) hB X k).val (B^k*i) ≤
          ((1+2*(2*C+1)*A)/q) * q^(k+1) * prediction X.val i :=
  chains hw hc inf_le_left hℓ hB hA hC (visits hν hS hp hℓ hβ hH hv hU) hE L

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wall
end
