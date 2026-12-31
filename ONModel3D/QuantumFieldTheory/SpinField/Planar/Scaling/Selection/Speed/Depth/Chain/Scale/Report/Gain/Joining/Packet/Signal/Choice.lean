module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signal.Prepare
import Mathlib.Tactic.Linarith
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Refine the three lookup requirements with the fourth moment and profile tests on the real arc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup

universe u
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Joining.Packet (Valid)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Recovery.Letter.Restart.Symmetry (bits Group3)
open Critical Filter MeasureTheory NonGaussian Stress
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (one combine)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Meet.Restart
open UniqueCFT.Report (Law)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A]
    {q r m L : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d δ τ freq z t Δ η : ℝ} {g : J → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {D : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits)}

open Recovery.Letter.Restart.Symmetry (Arranged Invariant)
open Equator.Window.Prediction (gap)
open Meet.Restart.Tagged
open Selection.Letter.Period.Magnetic (Trigonometric)

variable {p : RealTest} {μ : FieldLaw 2} {c : Spacing}

set_option maxHeartbeats 1200000 in
theorem choose_real (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ)
    (hc : (joint hν S p μ c).NeBot) (e : Tag.Gain)
    (hψ : Pack.Probe (μ.map fun ω => c.val • ω) ψ) (hi : Invariant ψ)
    (hg₀ : 0 < gain μ) (hC : Joining.Spherical.Cell.Choice.{u} μ Δ (Joining.Packet.probe μ c ψ) e) :
    ∃ ξ₀ > (0:ℝ), ∀ ξ ∈ Set.Ioc (0:ℝ) ξ₀,
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] {q r : ℕ}
      {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
      {ε d : ℝ} (h : Tag.Fits ν ε f R e d),
    ∃ θ > (0:ℝ), ∃ δ > (0:ℝ), ∃ w > (0:ℝ),
    ∀ τ η ρ : ℝ, 0 < τ → τ < w → 0 < η → 0 < ρ → ρ ≤ 1 →
    ∃ t ∈ Set.Ioc (0:ℝ) 1, ∃ (n : ℕ) (g : ↥(box n) → RealTest), Arranged g ∧
    (∀ j x, 3/8 < ‖x‖ → g j x = 0) ∧
    ∃ (D : (Tag.Slot (Piece.Row q r) ↥(box n) → ℝ) → Law (A × Tag.Bits))
      (L H χ : ℝ), Approximation (Normalize.table ↥(box n) t (Tag.channel e R ξ)) L H χ D ∧
      Trigonometric D ∧
      ∀ᶠ m : ℕ in atTop, let z := (width m:ℝ)^Δ
        2 ≤ m ∧ Joint hν hS h hψ.interior ξ θ (min τ (δ/2)) g m z t η D ∧
        LocalMatch hν hS h hψ.interior ξ (min d (min (min τ (δ/2)) θ)) g m z t D ∧
        (∀ a i, Mask.coefficient m (Tag.menu ψ f) g a i ≠ 0 → gap 0 i + 2 ≤ m) ∧
        (∀ k : ℕ, ∀ᶠ L in joint hν S p μ c, Tag.Ready ν (1/2) 2 g m z t ((combine m)^[k] L)) ∧
        Wall.Contract hν S (μ.map fun ω => c.val • ω) Δ ψ f e ξ δ t g m ρ D ∧
        ∀ β : Group3 →* Equiv.Perm A,
          Valid.{u} μ Δ c ψ (bits β) (reader h ψ ξ) (Lookup.channel ψ f g m z D) τ := by
  obtain ⟨K,B,D₀,α,C,hr,hg⟩ := Tagged.rate hν
  obtain ⟨hΔ₀,hΔ₁⟩ := Tagged.dimension hν hS hp hμ hΔ
  have hπ : Sphere.Positive (μ.map fun ω => c.val • ω) Δ :=
    Sphere.positive_map (Sphere.positive hν hS hp hμ hΔ) c.val
  obtain ⟨a,ha₀,href⟩ := Sphere.magnetic_reference hν hS hp hμ hΔ (scales hΔ) hπ hψ
  obtain ⟨u,hu,hn⟩ := Wall.contract hr hg Current.bounded_twist hS
    (Sphere.conformal_map hΔ c.val) hπ (by linarith only [hΔ₀]) hΔ₁
    hψ (Sphere.magnetic_square hν hS hp hμ c ψ) ha₀ href e
  obtain ⟨v,hv,hv'⟩ := Lookup.rules hν hS e hψ.interior hψ.positive hψ.nonneg hψ.margin hΔ₁
  obtain ⟨u',hu',hreal⟩ := Joining.Packet.Signal.prepare hν hS hp hμ hΔ hc e hψ hg₀ hC
  refine ⟨min (min u v) u',lt_min (lt_min hu hv) hu',?_⟩
  intro ξ hξ' A _ _ q r f R ε d h
  have hξ : ξ ∈ Set.Ioc (0:ℝ) (min u v) := ⟨hξ'.1,hξ'.2.trans (min_le_left _ _)⟩
  obtain ⟨w,hw₀,T₀,hT₀,hentry⟩ := hreal ξ ⟨hξ'.1,hξ'.2.trans (min_le_right _ _)⟩ h
  obtain ⟨θ,hθ,hjoint⟩ := hv' ξ ⟨hξ.1,hξ.2.trans (min_le_right _ _)⟩ h
  obtain ⟨δ,hδ,hw⟩ := hn ξ hξ.1 (hξ.2.trans (min_le_left _ _)) f R h.channel_stable
  refine ⟨θ,hθ,δ,hδ,w,hw₀,fun τ η ρ hτ hτ₀ hη hρ hρ' => ?_⟩
  obtain ⟨T,hT,hstep⟩ := hw ρ hρ hρ'
  obtain ⟨t,ht,ht₁,ht₂,hpass⟩ :=
    hjoint (min τ (δ/2)) (min T T₀) η (lt_min hτ (half_pos hδ)) (lt_min hT hT₀) hη
  obtain ⟨n,g,hrg,hg',ha'⟩ := Omit.prepared hν hS hp hμ hΔ hc hψ hi (half_pos ht)
    ((half_le_self ht.le).trans ht₁)
  obtain ⟨N,hN,hwall⟩ := Chain.Gain.margin h hψ.margin
  obtain ⟨L,hL,hF,H₁,hH₁,χ₁,hχ₁,hpair⟩ := hpass g hg'
  obtain ⟨H₂,hH₂,χ₂,hχ₂,hphys⟩ := hstep t ht (ht₂.trans (min_le_left _ _)) g L hL hF
  obtain ⟨H₃,hH₃,χ₃,hχ₃,hs₃⟩ := hentry t ht (ht₂.trans (min_le_right _ _)) g L hL hF
  obtain ⟨D,hD⟩ := exists_approximation (normalized _ R e t ξ) hL hF
    (show 0 < max (max H₁ H₂) H₃ from lt_max_of_lt_right hH₃) (lt_min (lt_min hχ₁ hχ₂) hχ₃)
  have hD₁ := hD.mono (le_max_left _ _) (min_le_left _ _)
  have hD₃ := hD.mono (le_max_right _ _) (min_le_right _ _)
  have hD' := hD₁.mono (le_max_right _ _) (min_le_right _ _)
  obtain ⟨_,_,hs⟩ := hD.smooth
  refine ⟨t,⟨ht,ht₁⟩,n,g,hrg,hg',D,_,_,_,hD,hD.trig,?_⟩
  filter_upwards [hphys hs hD.slope (fun x hx a => (hD'.close x hx a).2),
    hpair D (hD₁.mono (le_max_left _ _) (min_le_left _ _)),
    hwall g hg',eventually_ge_atTop (200*N),hs₃ D hD₃] with m hs' hj hw' hm ht₃
  refine ⟨by omega,hj.1,hj.2,fun a i hne => ?_,fun k => (ha' m k).mono fun _ h => Joining.Packet.Signal.promote h,
    hs',fun β => ht₃ (ha' m 0) β τ hτ₀⟩
  have hn : 200 ≤ width m/N :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (hm.trans (by unfold width; omega))
  have := hw' a i hne
  omega
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup
end
