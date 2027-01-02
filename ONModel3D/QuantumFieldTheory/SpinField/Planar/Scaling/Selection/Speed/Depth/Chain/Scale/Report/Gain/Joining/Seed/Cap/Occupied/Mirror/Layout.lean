module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror.Ground
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Exterior.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Reflected

/-! All child positions in the actual retained chart lie in the exterior used to decode the opposite side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror

open Finset MeasureTheory Critical Reference Network Network.Flow
open Recovery.Layer.Match
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Selection.Letter.Packet.Sensor (D)
open Selection.Letter.Packet.Field (child)
open Letter.Period.Magnetic.Report (Grading)
open Letter.Period.Magnetic.Initial.Window (View)
open Precision.Chart.Child (indices)
open Precision.Visit (chartLayout dilation_width dilation parent together flatten_word)
open Recovery.Letter (Word)
open Recovery.Smooth.Exterior.Ball (values)
open Equator.Rigid (normalizedLaw)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Frame κ} {Q : FieldLaw 2} {Δ : ℝ}
    {m R K N : ℕ} {v : Site} {V : Finset Site} {u b : ℝ}
    (ℓ : ℕ) (hV : V ⊆ box N) (hd : (Recovery.Letter.Bump.mesh N).val ≤ (Slot.scale F ℓ).val)
    (hp : ∃ p : ℤ, (Recovery.Letter.Bump.mesh N).val = F.period^p)
    (hb : ∀ x : ↥V, ‖Letter.Period.Magnetic.Report.center (m := N)
        ⟨x.val,hV x.property⟩‖ + (Recovery.Letter.Bump.mesh N).val / 2 ≤ b)
    (h₀ : ∀ x ∈ V, x-v ∉ box (Square.erase K (m+R+1))) (hk : 2 ≤ K)
    (hu : u < 1/2) (G : Grading F m)
local notation "M₀" => chartLayout ℓ hV hd hp hb
local notation "D₀" => district m R v N K
local notation "B₀" => Subtype.val (dilation F ℓ N)
local notation "L₀" => together (M₀) (Precision.Chart.Child.layout ℓ G hu (Equiv.toEmbedding (indices m)))

include h₀ in
theorem retained :
    Occupied.Exterior.Inside D₀ B₀ M₀ := by
  refine ⟨fun _ => le_rfl,?_⟩
  intro i x hx
  let z := V.equivFin.symm i
  change ‖x - (width N:ℝ)⁻¹ • embed z.val‖ ≤
    (dilation F ℓ N).val * ((Slot.scale F ℓ).val/2) at hx
  rw [dilation_width] at hx
  have hh : 0 < (width N:ℝ) := Nat.cast_pos.mpr (width_pos N)
  refine distant (h₀ z z.property) ?_
  have hs := mul_le_mul_of_nonneg_left hx hh.le
  change (width N:ℝ) * _ ≤ (width N:ℝ) * ((width N:ℝ)⁻¹/2) at hs
  rwa [← norm_smul_of_nonneg hh.le,smul_sub,smul_inv_smul₀ hh.ne',← mul_div_assoc,
    mul_inv_cancel₀ hh.ne'] at hs

include h₀ in
theorem retained_children :
    Occupied.Exterior.Inside D₀ B₀ L₀ :=
  (retained ℓ hV hd hp hb h₀).refine _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror
end
