module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Choice

/-! Select the line in advance for the actual two-color coefficient.
Every sufficiently accurate prepared update of this tagged table
has a small scalar image on that one interval. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg

open Critical MeasureTheory Filter Stress NonGaussian Reference
open Recovery.Letter.Restart.Symmetry (Group3 bits Adapted Invariant Arranged)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Restart.Tagged (reader)
open Recovery.Letter Recovery.Layer.Match
open Selection.Letter.Packet.Field (rebase)
open Selection.Letter.Packet.Field.Radial (System)
open Selection.Letter.Packet.Sensor (step)
open UniqueCFT.Report (Law)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p ψ : RealTest} {Q : FieldLaw 2} {c : Spacing} {Δ : ℝ}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {ρ : Group3 →* Equiv.Perm A} {q r : ℕ}
    {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {e : Tag.Gain} {ε d δ ξ : ℝ}

theorem chart (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (s : System Q Δ)
    (hc : (Meet.Restart.joint hν S p Q c).NeBot)
    (h : Tag.Fits ν ε f R e d) (hψ : Stair.Interior ψ) (ha : Adapted f R ρ)
    (hi : Invariant ψ) (hξ : 0 < ξ) (h₀ : 0 < start s c ψ e ξ) (hδ : 0 < δ) :
    let T := reader h ψ ξ
    let s₀ := start s c ψ e ξ
    Cell (bits ρ) (rebase Q c T) ∧
    ∃ κ > (0:ℝ), ∃ U : ℝ → Reader (A × Tag.Bits), let a := radius s₀ κ δ
      let V := fun y => rebase Q c (U y)
      Segment (bits ρ) T (T.law 0) s₀ κ δ a U ∧
      (∀ y, |y-s₀| ≤ a → Cell (bits ρ) (V y) ∧ coefficient s (V y) = y) ∧
      ∃ τ₀ > (0:ℝ), ∃ γ₀ ∈ Set.Ioc (0:ℝ) (1/4),
        ∀ {n m : ℕ} {g : ↥(box n) → RealTest}
          {D : (Tag.Slot (Piece.Row q r) ↥(box n) → ℝ) → Law (A × Tag.Bits)}
          {θ τ η γ t B H χ : ℝ}, τ ≤ τ₀ → γ ≤ γ₀ → Arranged g →
        Approximation (Normalize.table ↥(box n) t (Tag.channel e R ξ)) B H χ D →
        Prepared hν hS p Q Δ c h hψ ρ ξ θ δ τ η γ t g D m →
        let Γ := step Δ (Lookup.channel ψ f g m ((width m:ℝ)^Δ) D)
        Estimate s₀ a (fun y => coefficient s (Γ (V y))) ∧
        ∀ y, |y-s₀| ≤ a → Cell (bits ρ) (Γ (V y)) := by
  intro T s₀
  obtain ⟨κ,hκ,U,hU,τ₀,hτ₀,γ₀,hγ₀,happly⟩ :=
    arrange hν hS hp hQ s hc h hψ ha hi ξ h₀ hδ (weight_pos Δ).le
  let a := radius s₀ κ δ
  let V := fun y => rebase Q c (U y)
  have hv (y : ℝ) (hy : |y-s₀| ≤ a) : Cell (bits ρ) (V y) :=
    (Cell.finite (hU.finite y hy)).rebased Q c
  refine ⟨(Cell.finite (initial h hψ ha hi ξ)).rebased Q c,
    κ,hκ,U,hU,fun y hy => ⟨hv y hy,on_line s c h hξ h₀ (hU.affine y hy)⟩,τ₀,hτ₀,γ₀,hγ₀,?_⟩
  intro n m g D θ τ η γ t B H χ hτ hγ hg hD u Γ
  refine ⟨(happly hτ hγ u).2 (coefficient s) ?_,fun y hy =>
    (hv y hy).update (Lookup.interior ψ f g m _ D) (kernel ha hi hg hD _ _) Δ⟩
  exact ⟨initial_coefficient s c h hξ,bound s _ _,fun _ _ _ _ => bound s _ _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg
