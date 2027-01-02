module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Tag

/-! A single fixed finite collection of bounded tests suffices for all steps of the same dyadic dilation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade

open Critical NonGaussian Filter MeasureTheory
open Letter.Packet.Field.Annulus (region beyond)
open Recovery.Strong.Magnetic (info)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
local notation "Φ" => Field 2
open Equator.Rigid (normalizedKernel normalizedLaw)
open Letter.Packet.Field
open Letter.Packet.Field.Annulus (Local Prediction)
open Letter.Packet.Field.Plane (remote scales)
open Recovery.Layer.Match.Sphere (unit)
open Network.Height
open Network.Flow (radial)
open Stress (magneticExtension)
open Stress.Insertion.Radial (UnitRadius flow)
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} {r R : Spacing} {X Y : Φ → ℝ} {p n : ℕ}
local notation "step" => radial (normalizedKernel Q) Δ 2
local notation "Tags" => Window.readings (remote 0 unit)

open Network.Flow.Cut (weighted bounded_power)

def Damping (s : Radial.System Q Δ) (p : ℕ) (C : ℝ) :=
  ∀ {r X} (h : Local r X) (n : ℕ), ‖(step ^ n) (h.read s)‖ ≤
    C * ((∫ ω, |X ω| ∂(normalizedLaw Q).toMeasure) + ((2:ℝ)⁻¹ ^ p)^n * lpNorm X 2 (normalizedLaw Q).toMeasure)

theorem damping (s : Radial.System Q Δ) (hp : 0 < p) :
    ∃ C ≥ (1:ℝ), Damping s p C := by
  obtain ⟨m,z,w,_,he⟩ := remove s p
  choose l hl using fun i => (z i).property.2.1
  let L := ∑ i, |l i|
  let M := ‖weighted (Window.outer s ∘ z) w‖
  let q := (2:ℝ)⁻¹ ^ p
  have hq : 0 ≤ q := by unfold q; positivity
  have hv : 0 < 1-q := sub_pos.mpr (pow_lt_one₀ (by norm_num : (0:ℝ) ≤ 2⁻¹)
    (by norm_num) hp.ne')
  let C := max 1 (M*L/(1-q))
  have hc : 1 ≤ C := le_max_left _ _
  have ht : M*L + q*C ≤ C := by
    have h := (div_le_iff₀ hv).mp (show M*L/(1-q) ≤ C from le_max_right _ _)
    linarith
  have hz (i : Fin m) (ω : Φ) : |(z i).val ω| ≤ L :=
    ((hl i ω).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i => |l i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  refine ⟨C,hc,?_⟩
  intro r X h n
  have hw := bounded_power (B := weighted (Window.outer s ∘ z) w)
    (f := Window.outer s ∘ z) he.le (le_refl M) hq (by unfold L; positivity : 0 ≤ L)
    hc ht (h.read s) (∫ ω, |X ω| ∂(normalizedLaw Q).toMeasure) (integral_nonneg fun ω => abs_nonneg (X ω))
    (fun n i => tag s h (z i) (hz i) n) n
  exact hw.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (h.read_norm s) (pow_nonneg hq _))) (zero_le_one.trans hc))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade
end
