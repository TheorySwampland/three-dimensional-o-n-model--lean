module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Bridge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Predict
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Menu
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion.Recovery
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Recover the radial norm bound with an arbitrarily fixed clipping
height. A finite annular report is chosen before the list of lattice rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving

open Filter
open scoped Topology InnerProductSpace

open Critical Critical.Interaction MeasureTheory QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress (magneticExtension)
open Stress.Insertion.Radial (flow)
open Stress.Multiple.Expansion.Window (width)
open Planar.Recovery.Layer.Match.Sphere (rev)

variable {S : LatticeFamily} {b : ℕ → Length.Band} {a z : ℕ → Spacing} {Δ : ℝ}
  {L : ℕ → Infrared.Row} {G : ℝ → ℝ} {H : Dipole} {r u w : ℕ → ℝ}
  {Y : FieldLaw 2} {K : Kernel 2} {μ : FieldLaw 2}

open Correlation (tick tick_unit)
variable {p C M H₀ : ℝ} {n : ℕ}

private theorem comparison {x y z D T ε L N : ℝ}
    (hD : 0 < D) (hT : 0 < T) (hN : 0 ≤ N) (hL : 0 ≤ L)
    (h₁ : |x-y| ≤ D * L) (h₂ : |y-T*z| ≤ T * D * (ε/(2*T*D)))
    (h₃ : |z| ≤ N + ε/(2*T)) :
    |x| ≤ (D+1)*(L + T*N) + ε := by
  have h₄ : |x| ≤ |x-y| + (|y-T*z| + |T*z|) := by
    have he : x-y+(y-T*z+T*z) = x := by ring
    exact (congrArg abs he).symm.le.trans ((abs_add_le (x-y) (y-T*z+T*z)).trans
      (add_le_add le_rfl (abs_add_le _ _)))
  rw [abs_mul,abs_of_pos hT] at h₄
  have he : T * D * (ε/(2*T*D)) = ε/2 := by field_simp
  have hf : T * (N + ε/(2*T)) = T*N + ε/2 := by rw [mul_add]; field_simp
  rw [he] at h₂
  have hz := (mul_le_mul_of_nonneg_left h₃ hT.le).trans_eq hf
  linarith only [h₁,h₂,h₄,hz,hL,mul_nonneg (mul_nonneg hD.le hT.le) hN]

theorem recover (hS : IsRawField S) (h : Reheat.Realization S b a z Y)
    (hs : Scales Y Δ) (g : Chart (unitLaw Y) K Δ) (ha : Aligned L b a u)
    (hm : Menu S b a z Δ) (ht : Expansion.Trial L G H r u w Δ p C M H₀ n) :
    Expansion.Recovery L G H r u w g.image (form hS Δ a z L G H r w) := by
  intro A
  obtain ⟨D,hD,hbound⟩ := observe_bound hS A
  refine ⟨D+1,by positivity,fun j k T hT ε he => ?_⟩
  obtain ⟨R,hR⟩ := pulse_support hS Δ a z j k A
  obtain ⟨N,X,hX⟩ := hm (j+4+k) R (ε/(2*T*D)) (by positivity)
  obtain ⟨_,hw⟩ := ha.walls ht (j+4+k) T zero_lt_one
  filter_upwards [hX,hw,annular_bound hS h hs g j k X A
    (show 0 < ε/(2*T) by positivity)] with i hx hc hu
  let Z := pulse hS Δ a z j i A
  let Y₀ := layer L G H r u w (j+4+k) 1 i
  let F := fun n => annular hS Δ a z (j+4+k) i (X n)
  have hz (σ) : |Z σ| ≤ D := hbound _ _ _
  obtain ⟨l,hl⟩ := predict (W := F) hx.2 hT hD (clip_bound hT Y₀) hz hc.1 (hR i)
  have h₁ := clip_error hD (L i).state Y₀ Z hz T
  have hL : 0 ≤ Expansion.loss L G H r u w (j+4+k) T i :=
    integral_nonneg fun _ => abs_nonneg _
  rw [← ha.state i] at hl hu
  rw [← ha.read_pulse hS Δ G H r w j k i A]
  exact comparison hD hT (norm_nonneg _) hL h₁ hl (hu l)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving
end
