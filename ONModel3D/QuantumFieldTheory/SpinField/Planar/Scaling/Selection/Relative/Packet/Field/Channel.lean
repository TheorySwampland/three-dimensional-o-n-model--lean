module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Testing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Transfer
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Transfer.Row
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Line

/-! Differentiate the actual masked table at its stationary field
reader. The same reference tolerance controls every perturbation in
a larger strict subcell and every signed symmetry direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Critical MeasureTheory Filter Stress NonGaussian Reference
open Recovery.Letter.Restart.Symmetry (Group3 bits Adapted Arranged Invariant)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Restart.Tagged
open Recovery.Letter Recovery.Layer.Match
open Recovery.Layer.Band.Tree (combine extent)
open UniqueCFT.Report (Law)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p ψ : RealTest} {Q : FieldLaw 2} {c : Spacing} {Δ : ℝ}
    {A : Type} [Fintype A] [MeasurableSpace A] {ρ : Group3 →* Equiv.Perm A}
    {q r m n : ℕ} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {e : Tag.Gain} {ε d δ t freq : ℝ} {g : ↥(box n) → RealTest} {h : Tag.Fits ν ε f R e d}

theorem trial (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hΔ : ConformalLaw Q Δ)
    (hc : (Meet.Restart.joint hν S p Q c).NeBot) (hψ : Stair.Interior ψ)
    (h : Tag.Fits ν ε f R e d) (ρ : Group3 →* Equiv.Perm A)
    (hr : ∀ᶠ L in Meet.Restart.joint hν S p Q c,
      Tag.Ready ν (1/2) 2 g m ((width m:ℝ)^Δ) t L)
    (he : Recovery.Letter.Restart.Mask.Contract hν S (Q.map fun ω => c.val • ω)
      Δ ψ f R e freq δ t g m) :
    Trial (Q.map fun ω => c.val • ω) Δ (Omit.channel ψ f R e freq g m ((width m:ℝ)^Δ) t)
      (bits ρ) (reader h ψ freq) δ := by
  intro P T hP hT hn hn'
  exact Transfer.contract hν hS hp hQ hΔ hc hψ hr he hP.1 hT.1
    (ρ := ρ) hP.2 hT.2 hn.marker hn'.marker

variable [MeasurableSingletonClass A] {a : ℝ} {W : Reader (A × Tag.Bits)}
    {v : Letters (A × Tag.Bits)}

theorem calibrated (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hΔ : ConformalLaw Q Δ)
    (hc : (Meet.Restart.joint hν S p Q c).NeBot) (hψ : Stair.Interior ψ)
    (ha : Adapted f R ρ) (hi : Invariant ψ) (hg : Arranged g) (hδ : 0 < δ)
    (hr : ∀ᶠ L in Meet.Restart.joint hν S p Q c,
      Tag.Ready ν (1/2) 2 g m ((width m:ℝ)^Δ) t L)
    (he : Recovery.Letter.Restart.Mask.Contract hν S (Q.map fun ω => c.val • ω)
      Δ ψ f R e freq δ t g m)
    (hm : ∀ k, ∀ᶠ L in Meet.Restart.joint hν S p Q c, Tag.Match ν (min d (δ/2))
      (Omit.row h ψ freq g m ((width m:ℝ)^Δ) t L k)
      (Tag.ideal ν ψ f R h.continuous e freq (combine (extent m k) L)))
    (hw : Realizes (Q.map fun ω => c.val • ω) Δ
      (Omit.channel ψ f R e freq g m ((width m:ℝ)^Δ) t) v W a)
    (hx : Sensor.Approaches (Q.map fun ω => c.val • ω)
      (fun j => (Sensor.step Δ (Omit.channel ψ f R e freq g m ((width m:ℝ)^Δ) t))^[j]
        (reader h ψ freq)) W) :
    let π := Q.map fun ω => c.val • ω
    let K := Omit.channel ψ f R e freq g m ((width m:ℝ)^Δ) t
    Symmetry.Almost (bits ρ) π W ∧
      ∀ u, a ≤ u → u < 1/2 → Contraction π u (bits ρ) (G Δ K W) := by
  have hn : Near (Q.map fun ω => c.val • ω) (reader h ψ freq) δ W :=
    (close hν hS hp hQ hΔ hc hψ hm hx).trans_lt
      ((min_le_right _ _).trans_lt (half_lt_self hδ))
  have hW := Symmetry.actual ha hi hg hν hS hQ hΔ hx
  have ho := Thermal.Infrared.Wedge.Kernel.scaled_orthogonal
    (Equator.Rigid.cluster_orthogonal hν hS hQ) c.val
  have ht := trial hν hS hp hQ hΔ hc hψ h ρ hr he
  exact ⟨hW,fun _ hu hu' => hw.contraction (Sphere.conformal_map hΔ c.val) ho
    hW (Omit.kernel ha hi hg _ _ _ _ _) (Symmetry.Cell.of_erase rfl) ht hn hu hu'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
