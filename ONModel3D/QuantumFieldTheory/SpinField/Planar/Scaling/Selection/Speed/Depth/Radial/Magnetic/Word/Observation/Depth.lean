module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation.Post
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Log

/-! Fit the entire sparse path inside a single enlarged displacement window, including all translated starting cylinders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation

open Critical Reference Finset PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple outcome density stage Consistent outcome_nonneg)
open Magnetic.Word.Probe (Reads)
open Magnetic.Word.Trace (Post Near Path Support advance)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] [MeasurableSpace A]
    {m B j n : ℕ} {K : Channel (width m) A} {S T : Finset Site} {i : ℤ}
    {F : Kernel (↥S → A) I} {G : Kernel (↥T → A) J}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s k : ℕ} {x : X}
    {p q : Letters A} {M ε : ℝ}
open Magnetic.Word.Toll (evaluate)
open Meet.Reading (project)
variable {α : ℝ} {d : ℕ} {f g : X → Direction}
open Filter Real Meet
open Chain.Scale.Report (gap)
open scoped Topology
variable {l : Filter ℕ} {a : ℕ → ℝ} {D : ℕ} {v z : ℕ → ℤ → Letters A}
    {Z : Detector A X}

theorem lower (ha : PositiveScale l a) (hD : 1 ≤ D) :
    ∀ᶠ s in l, window a s ≤ depth a D s := by
  filter_upwards [ha.large] with s hs
  exact (le_mul_of_one_le_left (zero_le_one.trans hs) (by exact_mod_cast hD)).trans
    (lower_depth ..)

theorem top (ha : PositiveScale l a) (hD : 1 ≤ D) :
    Tendsto (depth a D) l atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [lower ha hD,ha.window_top.eventually_ge_atTop (n:ℝ)] with s hs hn
  exact Nat.cast_le.mp (hn.trans hs)

def capacity (B D : ℕ) := (B+1)*(D+2)+2*B

theorem fit (ha : PositiveScale l a) (D B : ℕ) :
    ∀ᶠ s in l, let j := depth a D s
               let L := window a s
               let C := capacity B D
               ((B+1:ℕ):ℝ) * (1+j:ℝ) ≤ C*L ∧ (j:ℝ)^B ≤ L^C := by
  filter_upwards [ha.upper_depth D,ha.large,ha.window_top.eventually_ge_atTop (D+1:ℝ)]
    with s hs h₀ h₁
  have hL := zero_le_one.trans h₀
  constructor
  · have h₂ : 1+(depth a D s:ℝ) ≤ ((D+2:ℕ):ℝ)*window a s := by
      push_cast
      linarith only [hs,h₀]
    refine (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)).trans ?_
    rw [← mul_assoc,← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right ..)) hL
  have hh := hs.trans (mul_le_mul_of_nonneg_right h₁ hL)
  rw [← sq] at hh
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hh B).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ h₀ (Nat.le_add_left ..)

theorem time {L : ℝ} {C : ℕ} (h : ((B+1:ℕ):ℝ) * (1+j:ℝ) ≤ C*L) (hi : i.natAbs ≤ B*j) :
    (i.natAbs:ℝ) ≤ C*L := by
  refine (Nat.cast_le.mpr hi).trans (le_trans ?_ h)
  rw [Nat.cast_mul]
  gcongr
  · exact Nat.le_succ _
  exact le_add_of_nonneg_left zero_le_one

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation
end
