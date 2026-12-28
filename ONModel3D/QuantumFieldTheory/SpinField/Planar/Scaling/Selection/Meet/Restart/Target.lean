module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Recover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Rate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Choose one tagged reader and its update directly on the
critical free state. The remaining finite-lattice checks are
normalization and accuracy of the auxiliary windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged

open Reference Reading Reading.Orbit MeasureTheory Filter NonGaussian Stress Critical
open Recovery.Letter Recovery.Layer.Match Equator.Window
open Recovery.Layer.Band.Tree (combine)
open UniqueCFT.Report (Law)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p ψ : RealTest} {μ : FieldLaw 2} {Δ s₀ s₁ : ℝ}

theorem target (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ)
    (hψ : Stair.Interior ψ) (h₀ : 0 < ψ 0) (hn : ∀ x, 0 ≤ ψ x)
    (hs₀ : 0 < s₀) (hs₁ : s₀ ≤ s₁) :
    ∃ (ε : ℝ) (c : Spacing) (q r : ℕ) (A : Type) (_ : Fintype A) (_ : MeasurableSpace A)
      (_ : MeasurableSingletonClass A) (_ : Nonempty A) (f : Piece.Row q r → RealTest)
      (R : Tag.Vector (Piece.Row q r) → Law A) (e : Tag.Gain) (d : ℝ)
      (h : Tag.Fits ν ε f R e d), 0 < ε ∧ (joint hν S p μ c).NeBot ∧
      ∃ freq₀ : ℝ, 0 < freq₀ ∧ ∀ freq : ℝ, 0 < freq → freq ≤ freq₀ →
      ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ {J : Type} [Fintype J] (g : J → RealTest),
      ∀ᶠ m : ℕ in atTop, ∀ z : ℝ,
        (∀ k : ℕ, ∀ᶠ L in joint hν S p μ c, Tag.Ready ν s₀ s₁ g m z t ((combine m)^[k] L)) →
        let K := update ψ f R e freq g m z t
        ∀ T : Table (A × Tag.Bits),
          (∀ V x, Tendsto (fun n => entries (K.push^[n] ((reader h ψ freq).sensor.draw
            (μ.map (fun ω => c.val • ω)))) V x) atTop (𝓝 (T V x))) →
          ∃ (u : Letters (A × Tag.Bits)) (hu : Stationary K T u),
            Mixing.Bound u 4200 ∧ Nonempty (Estimates hu.fixed) := by
  obtain ⟨K,B,D,α,C,hr,hg⟩ := rate hν
  obtain ⟨ε,c,q,r,A,fa,ma,sa,na,f,R,e,d,h,hε,hc,hu⟩ :=
    recover hν hS hp hμ hΔ (Ramp.Shell.average_free hν)
  refine ⟨ε,c,q,r,A,fa,ma,sa,na,f,R,e,d,h,hε,hc,?_⟩
  obtain ⟨u,hu₀,ht⟩ := h.target hr hg Current.bounded_twist h₀ hn hs₀ hs₁
  refine ⟨u,hu₀,fun freq hf hfu => ?_⟩
  obtain ⟨t,ht₀,ht₁,hm⟩ := ht freq hf hfu
  refine ⟨t,ht₀,ht₁,?_⟩
  intro J _ g
  filter_upwards [hm g] with m hm' z hready _ T he
  exact hu hψ freq interior he (matched hν hS h hψ (hm' z hready))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged
