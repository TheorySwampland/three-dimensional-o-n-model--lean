module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Quadratic.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Quadratic.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Uniform
import Mathlib.Tactic.Positivity

/-! Choose a common two-sided neighborhood after the disk, the cost and both signed comparisons are fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Quadratic

open Reference Finset Filter Metric
open scoped Classical Topology

variable {A : Type} [MeasurableSpace A] {σ δ K : ℝ} {t : ℂ}
    {f : ℂ → ℂ} {Z : Tilt A} {T : ℕ → Tilt A} {v : A → ℂ → ℂ}

def Ready (T : ℕ → Tilt A) (τ : ℝ) : Prop :=
  ∃ σ y a : ℝ, |σ| ≤ 1 ∧ σ*y^2 = τ ∧ |y| < a/2 ∧
    Tube (samples σ T) a ∧ CauchyRate (samples σ T)

open Acceleration.Register (Geometry)
variable {m : ℕ} {H r u d s : ℝ}

theorem two_sided [Fintype A] [Nonempty A] [MeasurableSingletonClass A]
    (g : Geometry m H r u d) (hs : 0 < s) (hd : ∀ i, (T i).Disk δ K)
    (h₁ : Packet.Comparison m H (samples 1 T) s)
    (h₂ : Packet.Comparison m H (samples (-1) T) s) :
    ∃ ε > (0:ℝ), ε ≤ δ ∧ ∀ τ : ℝ, |τ| < ε → Ready T τ := by
  obtain ⟨a,ha,_,_,hA,hA'⟩ :=
    h₁.estimates g hs (fun i => disk (σ := 1) (by norm_num) (hd i))
  obtain ⟨b,hb,_,_,hB,hB'⟩ :=
    h₂.estimates g hs (fun i => disk (σ := -1) (by norm_num) (hd i))
  refine ⟨min δ ((min a b/2)^2),lt_min (hd 0).pos (by positivity),min_le_left ..,?_⟩
  intro τ hτ
  have ht := (lt_min_iff.mp hτ).2
  have hh : |Real.sqrt (|τ|)| < min a b/2 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_lt' (by positivity)).mpr ht
  rcases le_total 0 τ with h|h
  · refine ⟨1,Real.sqrt |τ|,a,by norm_num,?_,hh.trans_le (by gcongr; exact min_le_left ..),hA,hA'⟩
    rw [Real.sq_sqrt (abs_nonneg _),one_mul,abs_of_nonneg h]
  refine ⟨-1,Real.sqrt |τ|,b,by norm_num,?_,hh.trans_le (by gcongr; exact min_le_right ..),hB,hB'⟩
  rw [Real.sq_sqrt (abs_nonneg _),abs_of_nonpos h,neg_one_mul,neg_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Quadratic
end
