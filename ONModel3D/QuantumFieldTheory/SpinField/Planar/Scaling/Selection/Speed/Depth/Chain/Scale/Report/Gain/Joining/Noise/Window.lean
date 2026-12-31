module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Noise.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tangent.Block.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Response
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Support and size of a scalar reconstruction. The dilation of
the hidden sample still uses n while the bounding box can be larger. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Noise

open Critical MeasureTheory Filter Reference
open UniqueCFT.Report (Law)
open Letter.Packet.Sensor (D)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Topology

variable {A : Type} [Fintype A] {μ : FieldLaw 2} {h : ℝ} {n : ℕ}

open StatisticalMechanics
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open Recovery.Letter
open scoped Classical

variable {W : Reader (A × Tag.Bits)} {j : Fin 2} {f ψ : RealTest} {S : Finset Site}
    {w : Site → ℝ} {m : ℕ} {C K c p : ℝ}

def capacity (m : ℕ) (h K : ℝ) := (K / (width m:ℝ)^3)*(width m:ℝ)^h

structure Window (S : Finset Site) (w : Site → ℝ) (m : ℕ) (h K : ℝ) : Prop where
  sites : S ⊆ box m
  small : ∀ i ∈ S, |w i| ≤ capacity m h K

def leg (h : ℝ) (n : ℕ) (ψ : RealTest) (j : Fin 2) (S : Finset Site)
    (w : Site → ℝ) (ω : Field 2) :=
  ∑ i ∈ S, w i * (Meet.Restart.shift i (D h n ω)) (componentTest (N := 2) j ψ)

def Probes (μ : FieldLaw 2) (h : ℝ) (ψ : RealTest) : Prop :=
  ∀ (j : Fin 2) (f : RealTest), HasCompactSupport ⇑f →
    ∃ (S : ℕ → Finset Site) (w : ℕ → Site → ℝ) (m : ℕ → ℕ) (K : ℝ), 0 ≤ K ∧
      Tendsto (fun n => (width (m n):ℝ)) atTop atTop ∧
      (∀ᶠ n in atTop, Window (S n) (w n) (m n) h K ∧
        (∀ i ∈ S n, Division.center n i ∈ tsupport ⇑f) ∧
        MemLp (fun ω : Field 2 => leg h n ψ j (S n) (w n) ω - ω (componentTest j f)) 2 μ.toMeasure) ∧
      Tendsto (fun n => ∫ ω, (leg h n ψ j (S n) (w n) ω - ω (componentTest j f))^2 ∂μ.toMeasure)
        atTop (𝓝 0)

theorem Window.card (a : Window S w m h K) :
    (S.card:ℝ)*capacity m h K ^ 2 ≤ K^2 * (width m:ℝ)^(2*h-3) := by
  have hp : 0 < (width m:ℝ) := Nat.cast_pos.mpr (width_pos m)
  refine (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card a.sites)) (sq_nonneg _)).trans_eq ?_
  rw [box_card,show 2*m+1 = width m from rfl,Nat.cast_pow,capacity,mul_pow,div_pow,
    Real.rpow_sub hp,Real.rpow_ofNat,show 2*h = h*(2:ℕ) by push_cast; ring,Real.rpow_mul_natCast hp.le]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Noise
