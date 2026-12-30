module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Latitude.Limit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Slope.Layer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform domination of each signed slice after its radius average.
The integrable majorant is a single difference of translated disk
readings and uses only the sup norm of the slice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Latitude

open Filter Metric Real Set
open Loop (patch)
open UniqueCFT.Entropy.Sweep (magnify)
open UniqueCFT.Entropy.Sweep.ArcLoop (orbit_re orbit_im orbit_norm)
open scoped Topology ComplexConjugate

variable {θ r s t h ε : ℝ} {z w : ℂ}

open Corner.Shape (angle radius)
open UniqueCFT.Entropy.Sweep (direction norm_mul_direction)

variable {q : ℝ}

open Corner (Rotations Polar)
open Corner.Shape (outer)
open Corner.Mix (Admissible)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_monotone)
open UniqueCFT.Modular.Inclusion (Ground)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {ξ : ℝ → H} {T c : ℝ} {η : ℝ → ℝ}

open Corner.Average (OrderedLayer Window avg)
open MeasureTheory
open UniqueCFT.Entropy.Sweep (orientation)

variable {K B : ℝ} {f : C(Circle, ℝ)}

theorem Short.interval (l : Short 1 h) (p : Polar G (ξ T)) (hg : Rotations G ξ)
    (ht : θ ∈ belt) (hr : r ∈ widths) :
    base G (ξ T) (r+ - (2*h)) 0 ≤ tubeCost G (ξ T) θ r h ∧
      tubeCost G (ξ T) θ r h ≤ base G (ξ T) (r+2*h) 0 := by
  obtain ⟨ha,hb⟩ := l.compare p hg ht hr
  refine ⟨le_trans ((ordered p).order fun z => ?_) ha,
    le_trans hb ((ordered p).order fun z => ?_)⟩
  · change r+ -(2*h) + 0 ≤ r + h * (bump θ z + -1)
    linarith only [l.length,mul_nonneg l.length.le (bump_range θ z).1]
  · change r + h * (bump θ z + 1) ≤ r+2*h + 0
    linarith only [mul_le_mul_of_nonneg_left (bump_range θ z).2 l.length.le]

theorem Short.distance (l : Short 1 h) (p : Polar G (ξ T)) (hg : Rotations G ξ)
    (ht : θ ∈ belt) (hr : r ∈ widths) :
    |tubeCost G (ξ T) θ r h - base G (ξ T) r 0| ≤
      base G (ξ T) (r+2*h) 0 - base G (ξ T) (r+ -(2*h)) 0 := by
  obtain ⟨ha,hb⟩ := l.interval p hg ht hr
  have hm := ((ordered p).rising 0).mono
  have hl := hm (show r+ -(2*h) ≤ r by linarith only [l.length])
  have hu := hm (show r ≤ r+2*h by linarith only [l.length])
  exact abs_le.mpr ⟨by linarith only [ha,hu],sub_le_sub hb hl⟩

theorem Short.bound_cost (l : Short 1 h) (p : Polar G (ξ T)) (hg : Rotations G ξ)
    (ht : θ ∈ belt) (hr : r ∈ widths) :
    |tubeCost G (ξ T) θ r h| ≤ size G (ξ T) := by
  have hn : 0 ≤ tubeCost G (ξ T) θ r h := Corner.Mix.reading_nonneg _ _ p.vacuum
  rw [abs_of_nonneg hn]
  exact (l.interval p hg ht hr).2.trans ((ordered p).bound _ _)

theorem Short.bound_response (l : Short 1 h) (p : Polar G (ξ T)) (hg : Rotations G ξ)
    (ht : θ ∈ belt) (hη : Continuous η) (hs : tsupport η ⊆ widths)
    (hk : 0 < K) (hb : ∀ r, |η r| ≤ K) :
    |response G (ξ T) θ η h| ≤ 4*K*size G (ξ T) := by
  let F r := base G (ξ T) r 0
  have hf := (ordered p).rising 0
  have hm : Monotone F := hf.mono
  have w : Window (fun r => |η r|) (49/100) (52/100) K := by
    refine ⟨by norm_num,hη.abs,?_,fun _ => abs_nonneg _,hk,hb⟩
    exact (tsupport_comp_subset (g := fun u : ℝ => |u|) abs_zero η).trans hs
  have hd : (∫ r, |η r * (tubeCost G (ξ T) θ r h - F r)|) ≤
      avg (fun r => |η r|) (fun r => F (r+2*h)) - avg (fun r => |η r|) (fun r => F (r+ -(2*h))) := by
    have hi := w.integrable (Corner.Average.mono_shift hm (2*h))
    have hj := w.integrable (Corner.Average.mono_shift hm (-(2*h)))
    rw [avg,avg,← integral_sub hi hj]
    refine integral_mono (integral_response p ht h hη hs).abs (hi.sub hj) fun r => ?_
    dsimp only
    rw [abs_mul,← mul_sub]
    by_cases hr : r ∈ tsupport η
    · exact mul_le_mul_of_nonneg_left (l.distance p hg ht (hs hr)) (abs_nonneg _)
    rw [image_eq_zero_of_notMem_tsupport hr,abs_zero,zero_mul,zero_mul]
  rw [response,abs_mul,abs_of_pos (inv_pos.mpr l.length),inv_mul_le_iff₀ l.length]
  refine abs_integral_le_integral_abs.trans (hd.trans ?_)
  refine (w.span hm hf.nonneg hf.bound (show -(2*h) ≤ 2*h by linarith only [l.length])).trans ?_
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Latitude
