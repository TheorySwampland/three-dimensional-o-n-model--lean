module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Preparation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Adjacent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Recover
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The actual tagged restart family of a single conformal cluster.
All one-table comparisons hold on every fixed number of steps. The
only two-table comparison used for stationary recovery is summability
of the conditional row differences at adjacent depths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged

open Reference Reading Reading.Orbit MeasureTheory Filter NonGaussian Stress Critical
open Recovery.Letter Recovery.Layer.Match Equator.Window
open Recovery.Layer.Band.Tree (combine extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {μ : FieldLaw 2} {Δ : ℝ}

theorem family (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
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
          (∀ k : ℕ, ∀ᶠ L in joint hν S p μ c, Tag.Match ν d (row h ψ freq g m z t L k)
            (Tag.ideal ν ψ f R h.continuous e freq (combine (extent m k) L))) ∧
          (Adjacent h (joint hν S p μ c) ψ freq g m z t →
            ∃ (T : Table (A × Tag.Bits)) (u : Letters (A × Tag.Bits))
              (hu : Stationary K T u), Mixing.Bound u 4200 ∧ Nonempty (Estimates hu.fixed) ∧
              ∀ V x, Tendsto (fun j => entries (K.push^[j] ((reader h ψ freq).sensor.draw
                (μ.map (fun ω => c.val • ω)))) V x) atTop (𝓝 (T V x))) := by
  obtain ⟨K,B,D,α,C,hr,hg⟩ := rate hν
  obtain ⟨ε,c,q,r,A,fa,ma,sa,na,f,R,e,d,h,hε,hc,hu⟩ :=
    recover hν hS hp hμ hΔ (Ramp.Shell.average_free hν)
  obtain ⟨ψ,hψ⟩ := Pack.rescaled_probe (cluster_unit hν hS hp hμ).1 c
  obtain ⟨u,hu₀,ht⟩ := h.target hr hg Current.bounded_twist hψ.positive hψ.nonneg
    (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1:ℝ)/2 ≤ 2)
  refine ⟨ε,c,q,r,A,fa,ma,sa,na,f,R,e,d,h,hε,hc,ψ,hψ,u,hu₀,fun freq hf hfu => ?_⟩
  obtain ⟨t,ht₀,ht₁,hm⟩ := ht freq hf hfu
  obtain ⟨n,g,hg',ha⟩ := prepare hν hS hp hμ hΔ hc hψ ht₀ ht₁
  refine ⟨t,ht₀,ht₁,n,g,hg',ha,?_⟩
  filter_upwards [hm g] with m hm'
  have hv := visits hν hS hp hμ hΔ hc m
  have hx := hm' _ (ha m)
  refine ⟨hx,fun he => ?_⟩
  obtain ⟨T,hT⟩ := limit h hν hS hψ.interior (hv 0).1.1 (hv 1).1.1 he
  obtain ⟨v,hs,hb,he'⟩ := hu hψ.interior freq interior hT (matched hν hS h hψ.interior hx)
  exact ⟨T,v,hs,hb,he',hT⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged
