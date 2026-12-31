module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Marginal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Panel

/-! Limits of finite conditional Taylor coefficients on moving laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder

open Filter Finset MeasureTheory Reference
open Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit.Moment (size price)
open Meet.Restart.Layer (supported_regular)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Reverse (Test normAt lift)
open LocalTest (regular)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {m k a n r : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    {I : Type*} {l : Filter I} {p : I → Letters A} {s : I → ℕ}
    {U : Ultrafilter I} {C d : ℝ}

open Update (Layers)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine)
open Chain.Scale.Report.Gain.Carrier (energy)
open Meet.Taylor (table kernel)
open UniqueCFT.Report (Law)
open PowerSeries (coeff)

section

variable {B : Type} [Fintype B] {P : I → Law B} {P₀ : Law B}
    {E X : I → B → ℝ} {E₀ X₀ : B → ℝ}
    (hp : ∀ x, Tendsto (fun i => (P i).mass x) l (𝓝 (P₀.mass x)))
    (he : ∀ x, Tendsto (fun i => E i x) l (𝓝 (E₀ x)))
    (hx : ∀ x, Tendsto (fun i => X i x) l (𝓝 (X₀ x)))

include hp he hx in
theorem numerator (n : ℕ) :
    Tendsto (fun i => coeff n (Meet.Taylor.series (P i) (E i) (X i))) l
      (𝓝 (coeff n (Meet.Taylor.series P₀ E₀ X₀))) := by
  simp only [Meet.Taylor.series_coeff,Law.mean]
  exact tendsto_finsetSum _ fun x _ => (hp x).mul ((hx x).mul (((he x).pow n).div_const _))

include hp he hx in
theorem coefficient (n : ℕ) :
    Tendsto (fun i => coeff n (Meet.Taylor.response (P i) (E i) (X i))) l
      (𝓝 (coeff n (Meet.Taylor.response P₀ E₀ X₀))) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have ht := (numerator hp he hx n).sub (tendsto_finsetSum (range n) fun j hj =>
      (ih j (mem_range.mp hj)).mul (numerator (X := fun _ => 1) (X₀ := 1)
        hp he (fun _ => tendsto_const_nhds) (n-j)))
    rw [Meet.Taylor.recursion]
    exact ht.congr' (.of_forall fun i => (Meet.Taylor.recursion _ _ _ n).symm)

end

theorem Base.posterior_mass (h : Base l p q) {S : Finset Site}
    {B : Type} [Fintype B] (L : (↥S → A) → Law B) (y : B) (x : ↥S → A) :
    Tendsto (fun i => ((table (p i) (h.positive i) S).posterior L y).mass x) l
      (𝓝 (((table q h.limit S).posterior L y).mass x)) := by
  have hm : Tendsto (fun i => ((table (p i) (h.positive i) S).bind L).mass y) l
      (𝓝 (((table q h.limit S).bind L).mass y)) := by
    simp only [Law.bind_mass,Law.mean]
    exact tendsto_finsetSum _ fun z _ => (h.tendsto S z).mul_const _
  simp only [Law.posterior_mass]
  exact ((h.tendsto S x).mul_const _).div hm (((table q h.limit S).bind L).positive y).ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder
end
