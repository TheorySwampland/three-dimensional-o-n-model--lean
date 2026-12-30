module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Omit.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Realize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Preparation

/-! Identify the field visits and the cubic action on the very same
stationary letter law. The frequencies, alphabet and marker bits remain
those of the original magnetic probe. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry

open Reference MeasureTheory Filter Critical NonGaussian Stress
open Meet Meet.Restart
open Recovery.Letter Recovery.Layer.Match
open Recovery.Layer.Band.Tree (combine extent)
open Recovery.Letter.Restart.Symmetry (Group3 Arranged Adapted Invariant site site_add site_box bits)
open UniqueCFT.Report (Law)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p ψ : RealTest} {μ : FieldLaw 2} {Δ : ℝ} {c : Spacing}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q r n m : ℕ} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {e : Tag.Gain} {ε d freq t z L H ξ : ℝ} {ρ : Group3 →* Equiv.Perm A}
    {g : ↥(box n) → RealTest}
    {D : (Tag.Slot (Piece.Row q r) ↥(box n) → ℝ) → Law (A × Tag.Bits)}
    {T : Table (A × Tag.Bits)} {v : Letters (A × Tag.Bits)}

theorem identify (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ)
    (hc : (joint hν S p μ c).NeBot) (h : Tag.Fits ν ε f R e d) (hψ : Stair.Interior ψ)
    (ha : Adapted f R ρ) (hi : Invariant ψ) (hrg : Arranged g)
    (hD : Approximation (Normalize.table ↥(box n) t (Tag.channel e R freq)) L H ξ D)
    (hm : ∀ k : ℕ, ∀ᶠ l in joint hν S p μ c,
      Tag.Match ν d (row h ψ freq g m z D l k)
        (Tag.ideal ν ψ f R h.continuous e freq (combine (extent m k) l)))
    (hu : Stationary (Lookup.channel ψ f g m z D) T v)
    (hT : ∀ V x, Tendsto (fun j => entries ((Lookup.channel ψ f g m z D).push^[j]
      ((Tagged.reader h ψ freq).sensor.draw (μ.map (fun ω => c.val • ω)))) V x) atTop (𝓝 (T V x))) :
    Tagged.Visits ν ε (Lookup.interior ψ f g m z D) v ∧
      ∃ U : Layer.Cubic Group3 (Lookup.channel ψ f g m z D) v,
        (∀ w, U.site w = site w.1) ∧ ∀ w, U.letter w = bits ρ w := by
  let K := Lookup.channel ψ f g m z D
  have hk : Mixing.Interior K := Lookup.interior ψ f g m z D
  have hmch := matched h ψ freq g m z D hν hS hψ hm
  have hv : Tendsto (fun l => law ν S (boxUnit hν) (Meet.Restart.mesh l)) (joint hν S p μ c)
      (𝓝 (μ.map (fun ω => c.val • ω))) := (Tagged.visits hν hS hp hμ hΔ hc m 0).1.1
  have hs := (Tagged.regular h ψ freq).samples (Tagged.tight h freq hψ) hS (R := id) hv
  have hw := (Tagged.stable h freq hψ hν hS).passes hmch
  rw [← hu.table] at hT
  have hall : Tagged.Visits ν ε hk v := fun k j hj => hs.visits hk hT (hw j hj) k
  let C : Layer.Cubic Group3 K v :=
    { site := site.comp (MonoidHom.fst _ _)
      letter := bits ρ
      add := fun w => site_add w.1
      cube := fun w => site_box w.1
      rule := kernel ha hi hrg hD m z
      law := fun w => Tagged.Omit.invariant_limit (K := K) (kernel ha hi hrg hD m z w)
        (Tagged.Omit.invariant_initial h ha hi hν hS hμ hΔ c.val freq w) hT }
  exact ⟨hall,C,fun _ => rfl,fun _ => rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry
