module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Entropy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Strip
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Strip
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The moving-temperature strip gap has a common limit for every
displacement approaching a prescribed physical radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Rectangle

open MeasureTheory Filter Set Real Metric
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Equator.Loop.Time
open Equator.Window.Pulse

structure Strips (b : ℕ → Length.Band) (C d : ℝ) : Prop where
  nonneg : 0 ≤ C
  positive : 0 < d
  buffer : ∀ i, BufferedExterior (entropy (b i)) C d
  separate : ∀ i, SeparatedStrips (entropy (b i)) C d
  partition : ∀ i, StripPartition (entropy (b i)) C d

def Limit (b : ℕ → Length.Band) (t : ℕ → ℝ) (U : Ultrafilter ℕ) (s z : ℝ) : Prop :=
  ∀ x : ℕ → ℝ, Tendsto x U (𝓝 s) →
    Tendsto (fun i => pairLog (entropy (b i)) (t i + x i)) U (𝓝 z)

variable {b : ℕ → Length.Band} {C d : ℝ} (a : Strips b C d)

include a

theorem Strips.bound : ∃ K ≥ (0:ℝ), ∀ i u, pairLog (entropy (b i)) u ∈ Icc 0 K := by
  let A := (C/d+4*d*siteBound)/2
  have hd := a.positive
  have hc := a.nonneg
  have hA : 0 ≤ A := by have := siteBound_nonneg; unfold A; positivity
  refine ⟨max (C/2) (d*A),le_max_of_le_left (by positivity),fun i u => ?_⟩
  have hs := strip (b i)
  have he := a.buffer i
  have hu : 0 < 2 * exp u := by positivity
  refine ⟨Tube.nonneg hs he u,?_⟩
  rcases le_total d (2*exp u) with h | h
  · apply le_max_of_le_left
    refine (mul_le_mul_of_nonneg_left (hs.gap_le he (a.separate i) hu h) (exp_pos u).le).trans_eq ?_
    field_simp
  · apply le_max_of_le_right
    have hv : stripCeiling (entropy (b i)) ≤ A := by
      refine csSup_le ⟨_,1,one_pos,rfl⟩ ?_
      rintro _ ⟨w,hw,rfl⟩
      exact he.rate_bound hs.submod hs.translate hs.nonneg hs.site hs.empty hd le_rfl hw
    have hm : stripGap (entropy (b i)) (2*exp u) ≤ A :=
      (sub_le_self _ (stripRate_nonneg hs.submod hs.translate hs.nonneg hs.site hu.le)).trans hv
    exact (mul_le_mul_of_nonneg_left hm (exp_pos u).le).trans
      (mul_le_mul_of_nonneg_right (by linarith only [h,exp_pos u]) hA)

theorem Strips.limit (t : ℕ → ℝ) (U : Ultrafilter ℕ) (s : ℝ) :
    ∃ z : ℝ, 0 ≤ z ∧ Limit b t U s z := by
  obtain ⟨K,_,hc⟩ := a.bound
  have fixed : ∀ᶠ i in U, pairLog (entropy (b i)) (t i+s) ∈ Icc 0 K :=
    Eventually.of_forall fun i => hc i (t i+s)
  obtain ⟨z,hz₀,hz⟩ := isCompact_Icc.ultrafilter_le_nhds'
    (U.map (fun i => pairLog (entropy (b i)) (t i+s))) fixed
  have hf : Tendsto (fun i => pairLog (entropy (b i)) (t i+s)) U (𝓝 z) := hz
  refine ⟨z,hz₀.1,fun x hx => ?_⟩
  let u (i : ℕ) := exp (x i-s)
  have hu : Tendsto u U (𝓝 1) := by
    simpa only [sub_self,exp_zero] using (hx.sub_const s).rexp
  have hw : Tendsto (fun i => 2*u i) U (𝓝 2) := by simpa using hu.const_mul 2
  let N (i : ℕ) := exp (t i+s)
  let F (i : ℕ) (w : ℝ) := N i * stripGap (entropy (b i)) (N i*w)
  have he (i) : F i 2 = pairLog (entropy (b i)) (t i+s) := by
    simp only [F,N,pairLog,mul_comm (exp (t i+s)) 2]
  let L := (2*(2*K)/(1/2)).toNNReal
  have hl : Tendsto (fun i => F i (2*u i)) U (𝓝 z) := by
    have hd := ((tendsto_iff_dist_tendsto_zero.mp hw).const_mul (L:ℝ)).add
      (tendsto_iff_dist_tendsto_zero.mp hf)
    rw [mul_zero,zero_add] at hd
    refine tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hd)
    have h₂ : (2:ℝ) ∈ ball (2:ℝ) (1-1/2) := mem_ball_self (by norm_num)
    filter_upwards [hw.eventually (ball_mem_nhds _ (by norm_num : (0:ℝ) < 1-1/2))] with i hi
    refine (dist_triangle _ (F i 2) _).trans (add_le_add ?_ (by rw [he]))
    exact (Lower.width (strip (b i)) (exp_pos _) (hc i)).dist_le_mul _ hi _ h₂
  have hv := hu.mul hl
  rw [one_mul] at hv
  refine hv.congr' (.of_forall fun i => ?_)
  have hi : u i * N i = exp (t i+x i) := by
    rw [show u i = exp (x i-s) from rfl,show N i = exp (t i+s) from rfl,
      ← exp_add,show x i-s + (t i+s) = t i+x i by ring]
  change u i * F i (2*u i) = pairLog (entropy (b i)) (t i + x i)
  dsimp only [F]
  rw [pairLog,← hi,← mul_assoc,show N i*(2*u i) = 2*(u i*N i) by ring]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Rectangle
end
