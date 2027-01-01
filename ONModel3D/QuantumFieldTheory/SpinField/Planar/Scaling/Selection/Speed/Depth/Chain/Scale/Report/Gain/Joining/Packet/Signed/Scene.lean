module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spectrum.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Projected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Track
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed.Report

/-! Project the Hilbert and annular reports of a moving reader with signed symmetry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed

open Critical MeasureTheory Reference Stress
open Letter.Packet.Field
open Letter.Packet.Field.Annulus (Local Prediction Track fraction shrink shrink_eq within beyond band
  tiled component_mem add_tangent variation_cost)
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (extent)
open Meet.Reading (Hilbert)
open Carrier.Balance (NormLE FixedOn)
open Spectrum (Base Admitted)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m n k j r t : ℕ} {q : Letters A} {β : Group3 →* Equiv.Perm A}
    {K : Channel (width m) A} {x : Base β K q} {F : Hilbert q}
    {R s : Spacing} {α κ d D c C b B e E : ℝ}
    {H X Z : Field 2 → ℝ} {V : Field 2 → A → ℝ} {Y : ℕ → Field 2 → ℝ}

open Recovery.Smooth.Exterior (core information information_le)
open Letter.Packet.Field.Annulus (Bounded scalar_sub)
open Letter.Packet.Field.Symmetry (scalar)

structure Scene (x : Base β K q) (R : Spacing) (κ : ℝ) where
  μ : FieldLaw 2
  Δ : ℝ
  W : Reader A
  a : ℝ
  u : ℝ
  wide : 2 < (width m:ℝ)
  actual : Realizes μ Δ K q W a
  margin : a + 2*R.val < u
  narrow : u < 1/2
  floor : ∀ ω b, κ ≤ (W.law ω).mass b
  conformal : ConformalLaw μ Δ
  signed : Spherical.SignedLaw μ
  separated : Recovery.Separation.Conditional μ (within 0 R.val) (beyond 0 R.val) (band 0 R.val)
  equivariant : Symmetry.Almost β μ W
  contract : Contraction μ u β (G Δ K W)

namespace Scene

variable (v : Scene x R κ)

abbrev Direction (V : Field 2 → A → ℝ) : Prop := Tangent v.μ v.u β V

theorem projected (hF : x.project F = F)
    (hr : Report v.μ v.W F H V)
    (hm : Bounded H) (hi : ∀ b, Measurable[information (core v.u)] fun ω => V ω b)
    (hc : ∀ ω, ∑ b, V ω b = 0) (hb : ∃ C, ∀ ω, Variation V ω ≤ C) :
    ∃ Z, v.Direction Z ∧
      (∀ p : ℕ, 0 < p → lpNorm (Variation Z) p v.μ.toMeasure ≤
        lpNorm (Variation V) p v.μ.toMeasure) ∧
      Report v.μ v.W F (scalar H) Z := by
  have hl (b) : Measurable fun ω => V ω b := (hi b).mono (information_le _) le_rfl
  refine ⟨Symmetry.average β V,Symmetry.tangent _ hi hc hb,
    fun p hp => Symmetry.signed_average_norm _ v.conformal v.signed hi hb hp,?_⟩
  let U := x.symmetric.action x.respects
  have he : (Fintype.card Group3:ℝ)⁻¹ • ∑ g, U.operator g F = F := by
    refine Eq.trans ?_ hF
    rw [Base.project,x.symmetric.project]
    exact congrArg ((Fintype.card Group3:ℝ)⁻¹ • ·)
      (Equiv.sum_comp (Equiv.inv Group3) (fun g => U.operator g F)).symm
  have ht := hr.signed_average_hilbert U (fun _ => rfl) (fun _ => rfl) v.conformal v.signed
    v.equivariant ((hm.mem _ 2).integrable one_le_two)
    (fun b => (component_mem hl hb _ 2 b).integrable one_le_two)
  rw [he] at ht
  exact ht

structure Stage (n : ℕ) (X : Field 2 → ℝ) (F : Hilbert q) (V : Field 2 → A → ℝ) : Prop where
  tangent : v.Direction V
  report : Report v.μ v.W F (scalar (tiled n X)) V

theorem correction (hx : Local s X) (hy : Prediction v.μ R X Z) (n : ℕ) :
    ∃ U, v.Direction U ∧
      (∀ p : ℕ, 0 < p → lpNorm (Variation U) p v.μ.toMeasure ≤
        4*(width n:ℝ)^3 * lpNorm X p v.μ.toMeasure) ∧
      ∀ F V, v.Stage n X F V → v.Stage n Z F (V+U) := by
  obtain ⟨T,hi,hc,hb,hl,hr⟩ := Annulus.replace q v.conformal v.actual.inside
    v.actual.room v.margin v.narrow v.separated hx hy n
  have hm := (hy.local.tiled n).sub (hx.tiled n)
  obtain ⟨Z,hZ,hN,hP⟩ := v.projected (map_zero x.project) hr hm hi hc hb
  refine ⟨Z,hZ,fun p hp => (hN p hp).trans (hl p hp),fun F V h => ?_⟩
  have h₁ := (hx.tiled n).scalar
  have h₂ := hm.scalar
  refine ⟨add_tangent h.tangent hZ,?_⟩
  have he := h.report.add hP h₁.measurable h₂.measurable h.tangent.measurable hZ.measurable
    (h₁.pair h.tangent) (h₂.pair hZ)
  rwa [add_zero,scalar_sub,add_sub_cancel] at he

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed
end
