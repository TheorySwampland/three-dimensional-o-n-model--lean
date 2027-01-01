module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Sample.Fit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fix the two wall thresholds before choosing any displaced scalar or magnetic direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source Source.Tail
open Price (Paid)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Frame} {z : Site}
    {f g : Point 2 → ℝ} {X Y : Observable}
    {A B C D H J K L M N R T U a b d k p q s u v w ε : ℝ}

open Source.Insertion (cov)
open Source.Expansion (Series Family measured affine)
open Equator.Quiet.Profile.Insertion (Pricing)
variable {P : Pricing F.ν B} {V W : Family}

open Transport.Gradient (Input fee)
open Expansion (Schedule bill actual corrected)
variable {x l t r : ℝ} {ω : Point 2 → ℝ} {S : Schedule F.ν B}

open Source.Lattice (Units scalePrice stretch lengthCost sourcePrice fieldCost chartDecay)
open Equator.Quiet.Profile.Insertion (cut cut_mem Edge)
variable {c y p₀ : Point 2} {σ m : ℝ}

open Equator.Quiet.Profile.Transport
variable {S₀ : Schedule ν B} {n k₀ : ℕ} {W₀ : Lattice.Window}
    {B₀ C₀ D₀ R₀ E : ℝ}

open scoped Topology
variable {v₁ : Ultrafilter ℕ} {G : ℕ → Frame} {w₁ : ℕ → Lattice.Window}
    {m₁ q₁ a₁ : ℕ → ℝ} {g₁ : Primitive.Control}

theorem prepare (h : Sampling.Trial v₁ ν G w₁ a₁ q₁ m₁ g₁ A d)
    (hc : S₀.C = g₁.cost) (hb : 0 < b) (n k₀ : ℕ) (J R₀ : ℝ) :
    ∀ᶠ i in v₁, Assembly S₀ n k₀ b J R₀ (G i) (w₁ i) (a₁ i) (q₁ i) (g₁.c*m₁ i) := by
  have ht := tendsto_exp_atTop.comp h.setup.top
  have hl := h.right.const_mul (2*S₀.P.U)
  rw [mul_zero] at hl
  filter_upwards [h.fit hc hb n J,ht.eventually_ge_atTop R₀,
    h.fine.eventually (eventually_ge_atTop (k₀:ℝ)),hl.eventually_le_const one_pos,h.slice]
    with i hf hh hr hj hs
  refine ⟨hf,hh,?_,?_⟩
  · apply (Nat.cast_le (α := ℝ)).mp
    refine le_trans ?_ (Nat.le_ceil _)
    linarith only [hr,Nat.cast_nonneg (α := ℝ) k₀]
  have hp := (exp_pos _).trans_le hs.scale
  rw [h.smooth i,sq,← mul_assoc]
  exact mul_le_of_le_one_left hp.le hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far
end
