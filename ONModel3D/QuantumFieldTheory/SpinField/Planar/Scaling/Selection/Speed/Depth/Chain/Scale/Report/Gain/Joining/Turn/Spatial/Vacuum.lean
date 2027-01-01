module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe.Component
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Frequency
import Mathlib.Tactic.NormNum

/-! Read the full word array by the actual magnetic vacuum. With no exterior letter in the trial there is no need to take a closed span of auxiliary measurements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe

open MeasureTheory Filter Finset Critical
open Recovery.Strong.Magnetic (Window info)
open Recovery.Strong.Exterior (Cylinder)
open Stress.Shear.Net.Law (inner_toLp integral_mul_eq_zero memLp_exp memLp_power)
open Thermal.Bond (Magnetic probe)
open QFTInfra.Foundation (Point)
open scoped Topology InnerProductSpace Classical
variable {U : Set (Point 2)} {μ : FieldLaw 2} (hm : FirstZero.RegularLaw μ)
open Network Network.Flow
open Letter.Period.Magnetic.Initial (Layout Polynomial channels)
open Letter.Period.Magnetic.Report (Grading)
open Letter.Packet.Sensor (D)
open Stress.Multiple.Expansion.Window (placeTest placeTest_support)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Bump (mesh)
open Visit (radius)
variable {κ : Type} {F : Frame κ} {m M N n : ℕ} (d : ℝ)

open Letter.Period.Magnetic.Initial (Tested)
open Letter.Period.Magnetic.Initial.Window (block compact)
open Letter.Period.Magnetic.Initial.Place (Invariant)
open Slot (Mass)
open Recovery.Letter (Word)
open Experiment.Reading (groupedReader)
open Reference (Reader)
open Chart.Child (word Pass display)
open Stress.Multiple.Expansion.Window (Block)
variable {A : Type} [Fintype A]
    {u : ℝ} (θ : Wide) (hA : 1 ≤ F.protect) (hu : u < 1/2) (o : F.Tables)
    {K : Interaction.Kernel 2} {Y : A → Mass F u} {T : Reader A} (ℓ : ℕ)
    (hs : (Slot.scale F ℓ).val/2 < 1/2) (G : Grading F m)
variable (hc : Stress.ConformalLaw μ d)
    (hw : Letter.Period.Magnetic.Initial.Admissible F θ d)
    (ho : Ordinary θ o K d)
    (hi : Invariant F (Flow.value F.cost F.period_pos o θ.width))
    (ht : Observes d θ hA hu o μ K Y T) (hm₀ : 0 < m)

open Visit (cylinder_tested cylinder_respects vacant vacant_compact vacant_integral vacant_value)
open Acceleration.Support (Space)
local notation "r" => Subtype.val (Slot.scale F ℓ)

def Direct (M : ℕ) (O : ContinuousMultilinearMap ℝ
    (fun _ : ↥(box M) => Space F (r/2) r {0}) ℝ) :=
  ∃ (N : ℕ) (hV : box M ⊆ box N)
    (hd : (Recovery.Letter.Bump.mesh N).val ≤ (Slot.scale F ℓ).val)
    (hp : ∃ p : ℤ, (Recovery.Letter.Bump.mesh N).val = F.period^p)
    (hv : Visit.radius M N < 1/2),
    O = display ℓ θ hA hs (Visit.chartLayout ℓ hV hd hp (Visit.border hV))
      (Letter.Period.Magnetic.Cylinder.read hA hv θ o (F.slice o θ.width))

include hc ho hi ht hm₀ in
theorem direct :
    ∃ O : ContinuousMultilinearMap ℝ (fun _ : ↥(box M) => Space F (r/2) r {0}) ℝ,
      Direct θ hA o ℓ hs M O ∧ Pass ℓ θ hA hs o O ∧ ∀ x : ↥(box M) → Word A m,
        O (fun i => word ℓ G hu hA θ Y (x i)) =
          ∫ ω, table d m M T x ω ∂μ.toMeasure := by
  obtain ⟨N,hN,hd,hp⟩ := Visit.fit G ℓ hm₀ (2*M+1)
  have hv := (small M hN).trans (by norm_num : (1:ℝ)/4 < 1/2)
  let R := Letter.Period.Magnetic.Cylinder.read hA hv θ o (F.slice o θ.width)
  have hb : Visit.Emits θ R d K vacant := by
    intro w hw'
    dsimp only [R]
    rw [Letter.Period.Magnetic.Cylinder.read_point,F.put_slice,vacant_integral,mul_one]
    exact ho _ ⟨w.property.1,w.property.2.1⟩ hw'
  have hr := cylinder_respects hA hv θ o hi
  have hy := ht _ hv R (cylinder_tested hA hv θ o) hr vacant vacant_compact hb
  have hV : box M ⊆ box N := fun _ hx =>
    mem_box_norm.mpr ((mem_box_norm.mp hx).trans (Nat.cast_le.mpr (by omega)))
  let L := Visit.chartLayout ℓ hV hd hp (Visit.border hV)
  refine ⟨display ℓ θ hA hs L R,⟨N,hV,hd,hp,hv,rfl⟩,Visit.keeps θ hA R o hv hi hr ℓ L hs,?_⟩
  intro x
  have hx := Visit.joint_read hc θ hA hu R o hv hi hr ℓ hs G hV hd hp (Visit.border hV) hy x
  have hh := moment_D d hc (measurable_const (a := (1:ℝ))) N m M T x
  simp only [moment,table,vacant_value,mul_one] at hh hx
  exact hx.trans hh.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe
end
