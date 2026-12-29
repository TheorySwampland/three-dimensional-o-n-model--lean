module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Omit.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Menu
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith

/-! All auxiliary probes are selected in a single orbit before
taking any odd width. Thus the two exact masked recursions share both
the calibration and its covariance at every finite depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged.Omit

open Reference MeasureTheory Filter Critical NonGaussian Stress
open Recovery.Letter Recovery.Layer.Band Recovery.Layer.Match
open Recovery.Layer.Band.Tree (combine extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open scoped Topology
open Recovery.Letter.Restart.Symmetry (Arranged Invariant)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p ψ : RealTest} {μ : FieldLaw 2} {Δ t : ℝ} {c : Spacing}
    {A : Type} [Fintype A] [MeasurableSpace A]
    {q r : ℕ} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {e : Tag.Gain} {ε d : ℝ} (h : Tag.Fits ν ε f R e d)

theorem prepared (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ)
    (hc : (joint hν S p μ c).NeBot)
    (hψ : Pack.Probe (μ.map (fun ω => c.val • ω)) ψ) (hi : Invariant ψ) (ht : 0 < t) (hu : t ≤ 1) :
    ∃ n : ℕ, ∃ g : ↥(box n) → RealTest, Arranged g ∧ (∀ j x, 3/8 < ‖x‖ → g j x = 0) ∧
      ∀ m k : ℕ, ∀ᶠ L in joint hν S p μ c,
        Tag.Ready ν (1/2) 2 g m ((width m:ℝ)^Δ) t ((combine m)^[k] L) := by
  obtain ⟨K,A,B,α,C,hr,ha⟩ := rate hν
  obtain ⟨n,g,hg,hs,hg'⟩ :=
    Recovery.Letter.Restart.Symmetry.menu hr ha Current.bounded_twist hΔ hψ hi ht hu
  refine ⟨n,g,hg,hs,fun m k => ?_⟩
  have hv := visits hν hS hp hμ hΔ hc m
  have hF : joint hν S p μ c ≤ atTop := inf_le_left.trans inf_le_left
  have he := hg' hS (grow m (k+1) hF) (hv (k+1)).1
  filter_upwards [(grow m k hF).eventually_ge_atTop 1,
    (hv k).2.eventually (Icc_mem_nhds (by norm_num : (1:ℝ)/2 < 1) (by norm_num : (1:ℝ) < 2)),
    he] with L hL hM hA
  refine ⟨hL,hM,?_⟩
  intro π i hi'
  rw [Function.iterate_succ_apply'] at hA
  exact hA π _ _ hi'

theorem coherent (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ)
    (hc : (joint hν S p μ c).NeBot)
    (hψ : Pack.Probe (μ.map fun ω => c.val • ω) ψ) (hi : Invariant ψ) :
    ∃ freq₀ : ℝ, 0 < freq₀ ∧ ∀ freq : ℝ, 0 < freq → freq ≤ freq₀ →
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∃ n : ℕ, ∃ g : ↥(box n) → RealTest,
      Arranged g ∧ (∀ j x, 3/8 < ‖x‖ → g j x = 0) ∧
      (∀ m k : ℕ, ∀ᶠ L in joint hν S p μ c,
        Tag.Ready ν (1/2) 2 g m ((width m:ℝ)^Δ) t ((combine m)^[k] L)) ∧
      ∀ᶠ m : ℕ in atTop, let z := (width m:ℝ)^Δ
        (∀ k : ℕ, ∀ᶠ L in joint hν S p μ c,
          Tag.Match ν d (row h ψ freq g m z t L k)
            (Tag.ideal ν ψ f R h.continuous e freq (combine (extent m k) L))) ∧
        Adjacent h ψ freq g m z t (joint hν S p μ c) := by
  obtain ⟨K,B,D,α,C,hr,hg⟩ := rate hν
  obtain ⟨hΔ₀,hΔ₁⟩ := dimension hν hS hp hμ hΔ
  have hπ : Sphere.Positive (μ.map fun ω => c.val • ω) Δ :=
    Sphere.positive_map (Sphere.positive hν hS hp hμ hΔ) c.val
  obtain ⟨a,ha,href⟩ := Sphere.magnetic_reference hν hS hp hμ hΔ (scales hΔ) hπ hψ
  obtain ⟨u,hu,hn⟩ := Recovery.Letter.Restart.Mask.contract hr hg Current.bounded_twist hS
    (Sphere.conformal_map hΔ c.val) hπ (by linarith only [hΔ₀]) hΔ₁
    hψ (Sphere.magnetic_square hν hS hp hμ c ψ) ha href f h.channel_stable h.analytic
  obtain ⟨v,hv,hm⟩ := Recovery.Letter.Restart.Mask.precise h hr hg Current.bounded_twist
    hψ.positive hψ.nonneg
    (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1:ℝ)/2 ≤ 2) hΔ₁
  refine ⟨min u v,lt_min hu hv,fun freq hf hf' => ?_⟩
  obtain ⟨δ,T,hδ,hT,hstep⟩ := hn freq hf (hf'.trans (min_le_left _ _))
  obtain ⟨t,ht,ht₁,ht₂,hpass⟩ := hm freq hf (hf'.trans (min_le_right _ _)) δ T hδ hT
  obtain ⟨n,g,hrg,hg',ha'⟩ := prepared hν hS hp hμ hΔ hc hψ hi ht ht₁
  refine ⟨t,ht,ht₁,n,g,hrg,hg',ha',?_⟩
  filter_upwards [hstep t ht ht₂ g,hpass g] with m h₁ h₂
  intro z
  have hi := h₂ (ha' m)
  exact ⟨fun k => (hi k).mono fun _ hx => hx.mono (min_le_left _ _),
    adjacent h hν hS hp hμ hΔ hc hψ.interior freq g m t (ha' m)
      (fun k => (hi k).mono fun _ hx => hx.mono (min_le_right _ _)) h₁⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged.Omit
end
