module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Heat.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Test

/-! The inward reading is tested against an ordinary exterior
product on the same magnetic probability space. To vary the
exponent, change the interior word before applying this identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Reflection

open Filter Finset MeasureTheory Critical Stress QFTInfra.Foundation
open Critical.Interaction (Kernel)
open Stress.Geometry
open Stress.Multiple.Expansion.Window (Block Word Valid kelvin kelvin_acts)
open Stress.Shear.Net.Window (mass Atom)
open Stress.Insertion.Radial (state)
open Spherical (Data Hall CompactBound)
open scoped Classical Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ d C ε : ℝ}
    {I : Type*} {l : Filter I} {k : I → Kernel 2} {δ : I → ℝ}

open Reference
open Letter.Packet.Field (mean mean_measurable abs_mean_le)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Packet.Sensor (Approaches step)
open scoped BoundedContinuousFunction

variable {A : Type} [Fintype A] {m n : ℕ} {L : Channel (width m) A}
    {U W : Reader A} {V : I → Reader A} {P : I → FieldLaw 2}
    {G : I → Reference.Source}

open Stress.Shear.Net.Window (radial radial_eq interior_of_valid)
open Stress.Shear.Net.Law (product_ae)
open Letter.Packet.Field.Annulus (Local)
open Spherical.Heat (vector represents)
variable {r : Spacing} {G₀ : Reference.Source} {X : Field 2 → ℝ}

theorem observe (s : Data Q K Δ) (hg : Reference.Generates G₀ Q)
    (hx : Local r X) (w : Word) :
    ⟪Spherical.Heat.read s hg hx,w.vector (magneticExtension K) Δ⟫ =
      ∫ ω, X ω * ((w.block.invert Δ).place Δ r 0).value ω ∂Q.toMeasure := by
  let a : Atom := ⟨w.block,interior_of_valid w.valid⟩
  have he := (Spherical.inward_inner s 0 r (vector hg hx) a).symm
  have hu : radial K Δ a.val = w.vector (magneticExtension K) Δ :=
    radial_eq s.conformal w.valid
  rw [hu] at he
  exact he.trans (Spherical.inner_ae (represents hg hx)
    (product_ae s.products ((w.block.invert Δ).place Δ r 0).tests))

theorem observe_adjusted (s : Data Q K d) (hg : Reference.Generates G₀ Q)
    (hx : Local r X) (w : Word) (Δ : ℝ) :
    ⟪Spherical.Heat.read s hg hx,(adjusted w Δ d).vector (magneticExtension K) d⟫ =
      ∫ ω, X ω * ((w.block.invert Δ).place d r 0).value ω ∂Q.toMeasure := by
  rw [observe,adjust_back]

theorem Tests.adjusted_pair (t : Tests l P V Q W) (hd : Tendsto δ l (𝓝 Δ))
    (s : Data Q K Δ) (hg : Reference.Generates G₀ Q)
    (si : ∀ i, Data (P i) (k i) (δ i)) (hi : ∀ i, Reference.Generates (G i) (P i))
    {g : I → Recovery.Letter.Word A n → ℝ} {f : Recovery.Letter.Word A n → ℝ}
    (hf : Tendsto g l (𝓝 f)) (hx : Local r (mean W n f))
    (hy : ∀ i, Local r (mean (V i) n (g i))) (w : Word) :
    Tendsto (fun i => ⟪Spherical.Heat.read (si i) (hi i) (hy i),
      (adjusted w Δ (δ i)).vector (magneticExtension (k i)) (δ i)⟫) l
      (𝓝 ⟪Spherical.Heat.read s hg hx,w.vector (magneticExtension K) Δ⟫) := by
  rw [observe]
  exact (t.placed hd hf (w.block.invert Δ) r).congr
    fun i => (observe_adjusted (si i) (hi i) (hy i) w Δ).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Reflection
end
