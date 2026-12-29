module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Together
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Geometric

/-! Two calibrated physical trajectories with a common final
angular sample. The remaining one-step comparison only uses
deterministic vectors, at a single site, at each fixed depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged

open Reference Reading Reading.Orbit MeasureTheory Filter NonGaussian Stress Critical
open Recovery.Letter Recovery.Layer.Match
open Recovery.Layer.Band.Tree (combine extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {μ : FieldLaw 2} {Δ : ℝ}

theorem paired (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ) :
    ∃ (ε : ℝ) (c : Spacing) (q r : ℕ) (A : Type) (_ : Fintype A) (_ : MeasurableSpace A)
      (_ : MeasurableSingletonClass A) (_ : Nonempty A) (f : Piece.Row q r → RealTest)
      (R : Tag.Vector (Piece.Row q r) → Law A) (e : Tag.Gain) (d : ℝ)
      (h : Tag.Fits ν ε f R e d), 0 < ε ∧ (joint hν S p μ c).NeBot ∧
      ∃ ψ : RealTest, Pack.Probe (μ.map (fun ω => c.val • ω)) ψ ∧
      ∃ freq₀ : ℝ, 0 < freq₀ ∧ ∀ freq : ℝ, 0 < freq → freq ≤ freq₀ →
      ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∃ n : ℕ, ∃ g : ↥(box n) → RealTest,
        (∀ j x, 3/8 < ‖x‖ → g j x = 0) ∧
        (∀ m k : ℕ, ∀ᶠ L in joint hν S p μ c,
          Tag.Ready ν (1/2) 2 g m ((width m:ℝ)^Δ) t ((combine m)^[k] L)) ∧
        ∀ᶠ m : ℕ in atTop,
          let z := (width m:ℝ)^Δ
          let K := update ψ f R e freq g m z t
          (∀ k : ℕ, ∀ᶠ L in joint hν S p μ c,
            let W := combine (extent m k) (combine m L)
            let U := Tag.ideal ν ψ f R h.continuous e freq W
            Tag.Match ν d (longer h ψ freq g m z t k L) U ∧
            Tag.Match ν d (shorter h ψ freq g m z t k L) U) ∧
          ((∀ k, ∀ η : ℝ, 0 < η → ∀ᶠ L in joint hν S p μ c,
            idealLoss h ψ freq g m z t k L ≤ gap h ψ freq g m z t k L/16 + η) →
            ∃ (T : Table (A × Tag.Bits)) (u : Letters (A × Tag.Bits))
              (hu : Stationary K T u), Mixing.Bound u 4200 ∧ Nonempty (Estimates hu.fixed) ∧
              ∀ V x, Tendsto (fun j => entries (K.push^[j] ((reader h ψ freq).sensor.draw
                (μ.map (fun ω => c.val • ω)))) V x) atTop (𝓝 (T V x))) := by
  obtain ⟨ε,c,q,r,A,fa,ma,sa,na,f,R,e,d,h,hε,hc,ψ,hψ,u,hu₀,ht⟩ :=
    family hν hS hp hμ hΔ
  refine ⟨ε,c,q,r,A,fa,ma,sa,na,f,R,e,d,h,hε,hc,ψ,hψ,u,hu₀,fun freq hf hfu => ?_⟩
  obtain ⟨t,ht₀,ht₁,n,g,hg,hg',hm⟩ := ht freq hf hfu
  refine ⟨t,ht₀,ht₁,n,g,hg,hg',?_⟩
  have ha := adjacent h (joint hν S p μ c) ψ freq g hν (dimension hν hS hp hμ hΔ).2 ht₀
  filter_upwards [hm,ha] with m h₁ h₂
  exact ⟨together h hν hS hp hμ hΔ hc h₁.1,fun he => h₁.2 (h₂ he)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged
