module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Omit.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Realize

/-! A fixed letter law with the central fine site outside the
support of every coarse reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged.Omit

open Reference Reading Reading.Orbit MeasureTheory Filter NonGaussian Stress Critical
open Recovery.Letter Recovery.Layer.Match
open Recovery.Layer.Band.Tree (combine extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {μ : FieldLaw 2} {Δ η : ℝ}

/-- The tolerance is requested before choosing the alphabet or
the odd side length. All positive powers refer to the same actual
stationary distribution. -/
theorem stationary (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ)
    (hη : 0 < η) :
    ∃ (ε : ℝ) (c : Spacing) (q r : ℕ) (A : Type) (_ : Fintype A) (_ : MeasurableSpace A)
      (_ : MeasurableSingletonClass A) (_ : Nonempty A) (f : Piece.Row q r → RealTest)
      (R : Tag.Vector (Piece.Row q r) → Law A) (e : Tag.Gain) (d : ℝ)
      (h : Tag.Fits ν ε f R e d), 0 < ε ∧ ε ≤ η ∧ (joint hν S p μ c).NeBot ∧
      ∃ ψ : RealTest, Pack.Probe (μ.map (fun ω => c.val • ω)) ψ ∧
      ∃ freq₀ : ℝ, 0 < freq₀ ∧ ∀ freq : ℝ, 0 < freq → freq ≤ freq₀ →
      ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∃ n : ℕ, ∃ g : ↥(box n) → RealTest,
        (∀ j x, 3/8 < ‖x‖ → g j x = 0) ∧
        (∀ m k : ℕ, ∀ᶠ L in joint hν S p μ c,
          Tag.Ready ν (1/2) 2 g m ((width m:ℝ)^Δ) t ((combine m)^[k] L)) ∧
        ∀ᶠ m : ℕ in atTop,
          let z := (width m:ℝ)^Δ
          let K := channel ψ f R e freq g m z t
          (0 : Site) ∉ K.cell ∧ Mixing.Interior K ∧
          (∀ k : ℕ, ∀ᶠ L in joint hν S p μ c,
            Tag.Match ν d (row h ψ freq g m z t L k)
              (Tag.ideal ν ψ f R h.continuous e freq (combine (extent m k) L))) ∧
          Adjacent h ψ freq g m z t (joint hν S p μ c) ∧
          ∃ (T : Table (A × Tag.Bits)) (u : Letters (A × Tag.Bits))
            (hu : Stationary K T u), Mixing.Bound u 4200 ∧ Nonempty (Estimates hu.fixed) ∧
            Visits ν η (K := K) interior u ∧
            ∀ V x, Tendsto (fun j => entries (K.push^[j] ((reader h ψ freq).sensor.draw
              (μ.map (fun ω => c.val • ω)))) V x) atTop (𝓝 (T V x)) := by
  obtain ⟨ε,c,q,r,A,fa,ma,sa,na,f,R,e,d,h,hε,hη',hc,hu⟩ := realize hν hS hp hμ hΔ hη
  obtain ⟨ψ,hψ⟩ := Pack.rescaled_probe (cluster_unit hν hS hp hμ).1 c
  obtain ⟨u,hu₀,ht⟩ := contracted h hν hS hp hμ hΔ hc hψ
  refine ⟨ε,c,q,r,A,fa,ma,sa,na,f,R,e,d,h,hε,hη',hc,ψ,hψ,u,hu₀,fun freq hf hfu => ?_⟩
  obtain ⟨t,ht₀,ht₁,n,g,hg,hready,hm⟩ := ht freq hf hfu
  refine ⟨t,ht₀,ht₁,n,g,hg,hready,?_⟩
  filter_upwards [hm] with m hm'
  intro z K
  have hv := visits hν hS hp hμ hΔ hc m
  obtain ⟨T,hT⟩ := limit h ψ freq g m z t hν hS hψ.interior (hv 0).1.1 (hv 1).1.1 hm'.2
  obtain ⟨v,hs,hb,he,hw⟩ := hu hψ.interior freq interior hT
    (matched h ψ freq g m z t hν hS hψ.interior hm'.1)
  exact ⟨omitted,interior,hm'.1,hm'.2,T,v,hs,hb,he,hw,hT⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged.Omit
end
