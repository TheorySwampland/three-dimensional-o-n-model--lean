module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Mesh.Recording
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Reconstruction.Regular
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Axis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! For a fixed public design the channels of the lattice net converge jointly
in law and in all moments. The state, the mesh and the magnetic unit move
along a realization, and the lattice width of the net has a fixed physical
size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open QFTInfra.Foundation
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Posterior (Axis)
open Stress.Shear.Net.Law
open Limit (Key Data Motion Joint vector color spin tests probe_motion shape shape_compact
  shape_scaled averageTest_motion project project_preserving)
open Equator.Rigid.Special.Report.Mesh (sensorTest cellTests cellTests_eq)
open scoped Topology

variable (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ))
    {M : ℝ} (t : Spacing) (ω : Grid.Net.Public H) (u : Response.Test)

theorem cell_motion {ν : ℕ → Grid.Law} {e z : ℕ → Spacing} {ℓ : ℕ → ℝ} {c : ℝ}
    (he : Vanishing e) (hℓ : ∀ᶠ j in atTop, (e j).val * ℓ j = t.val)
    (hc : Tendsto (fun j => Grid.normalization (ν j) (ℓ j) / ((e j).val^3 * (z j).val)) atTop (𝓝 c))
    (y : Key (Grid.Net.Index k M)) :
    Motion (fun j => cellTests W H k hk M t ω u (ν j) (fun _ => z j) (e j) (ℓ j) 0 y)
      (tests W H k hk M 3 t ω u c 0 y) := by
  rcases y with ⟨i,b,j⟩ | j
  · change Motion (fun j => sensorTest W k hk ω.2.1 (H.height ω.2.2 i) b t (ν j) (fun _ => z j)
      (e j) (ℓ j) _) (Sensor.sample (Limit.window W c) k hk ω.2.1 (H.height ω.2.2 i) b 3 t _)
    rw [← shape_scaled]
    refine averageTest_motion (shape_compact W k hk ω.2.1 (H.height ω.2.2 i) b t)
      (by rw [sub_self,Real.rpow_zero,mul_one]; exact hc) he ?_
    have ho := he.smul_const (Stress.Fixed.Construction.Mesh.Root.offset ω.1)
    rw [zero_smul] at ho
    have hz := ho.add (tendsto_const_nhds (x := t.val • Grid.turn ω.2.1 (Grid.Net.relative k i)))
    refine (hz.congr' ?_).trans (by simp only [Sensor.position,zero_add]; exact le_rfl)
    filter_upwards [hℓ] with j hj
    have h₀ : Grid.embed 0 = 0 := by ext i; simp [Grid.embed]
    dsimp only [Grid.Net.center]
    rw [h₀,add_zero,smul_add,smul_smul,hj]
  · fin_cases j
    · exact probe_motion u.compact_left he
    · exact probe_motion u.compact_right he

variable {S : LatticeFamily} {Q : FieldLaw 2} {b : ℕ → Length.Band} {a z : ℕ → Spacing}
    {η c C : ℝ} {ℓ : ℕ → ℝ}

/-- The law of the channels on one row, as a law of field readings. -/
def channelLaw (S : LatticeFamily) (b : Length.Band) (a z : Spacing) (ℓ : ℝ) :
    ProbabilityMeasure (Data (Grid.Net.Index k M)) :=
  project (law (XY.freeState b) S (fun _ => z) a) color
    (cellTests W H k hk M t ω u (XY.freeState b) (fun _ => z) a ℓ 0)

theorem recording (h : Realization S b a z Q) (hS : IsRawField S) (hg : Growth η c C)
    (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hℓ : ∀ᶠ j in atTop, (a j).val * ℓ j = t.val) :
    Joint (fun j => channelLaw W H k hk (M := M) t ω u S (b j) (a j) (z j) (ℓ j))
      (project Q color (tests W H k hk M 3 t ω u (unitMass Q t.val) 0)) :=
  Limit.joint (fun j => Length.Newton.Reconstruction.law_regular
      (Length.Return.Active.band (b j)) hS _ _)
    h.field color
    (cell_motion W H k hk t ω u h.fine hℓ (conversion_limit h hS hg hη hc hC t.property hℓ))

theorem channel_preserving (hS : IsRawField S) (hl : 4 ≤ (k:ℝ)) (hM : 1 ≤ M)
    (b : Length.Band) (a z : Spacing) {ℓ : ℝ} (hℓ : 4 ≤ ℓ) (h : a.val * ℓ = t.val) :
    MeasurePreserving (spin (Grid.Net.table W (XY.freeState b) H k ℓ M ω) (fun _ => z) a u 0)
      (XY.freeState b).toMeasure (channelLaw W H k hk (M := M) t ω u S b a z ℓ).toMeasure := by
  have he := project_preserving (law (XY.freeState b) S (fun _ => z) a) color
    (cellTests W H k hk M t ω u (XY.freeState b) (fun _ => z) a ℓ 0)
  have hs : MeasurePreserving (fun σ => z.val • S a σ) (XY.freeState b).toMeasure
      (law (XY.freeState b) S (fun _ => z) a).toMeasure :=
    ⟨(lattice_scaled hS (fun _ => z) a).1,rfl⟩
  have hd := he.comp hs
  rw [show vector color (cellTests W H k hk M t ω u (XY.freeState b) (fun _ => z) a ℓ 0) ∘
      (fun σ => z.val • S a σ) =
      spin (Grid.Net.table W (XY.freeState b) H k ℓ M ω) (fun _ => z) a u 0 from
    funext (cellTests_eq W H k hk t ω u hS hl hM hℓ h 0)] at hd
  exact hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read
end
