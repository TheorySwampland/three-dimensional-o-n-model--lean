module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Center.Board
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Paying for the center of the modified disk -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening

open Filter MeasureTheory Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open Window.Pulse.Tube (Box)
open Slot Buffer

variable {S : Finset Sweep.Site → ℝ} {Λ : ℕ → Finset Sweep.Site}
    {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {r l e a δ η K b C d : ℝ} {z : ℂ} {ω : Circle × ℂ}

open Slot.Step
variable {A B H G X Z : Set ℂ} {F : Frame}
variable {s t : ℝ} {j : Side}

namespace Center

theorem enter (hr : 0 < r) (hs : 0 < s) (hu : s ≤ 1/65536)
    (hl : 7*s ≤ l) : (board r s).lower ⊆ start r l s := by
  intro z hz
  have hi := near hr hs hu hl hz.1.1
  have hy : 0 < z.im := hi.2
  have he : z.im-(r-32*s^2*r) < 0 := hz.1.2
  have hx := (near_iff.mp hz.1.1).1
  have hc := mul_pos (sq_pos_of_pos hs) hr
  have hd : z ∈ D r := by
    rw [disk]
    apply (sq_lt_sq₀ (norm_nonneg _) hr.le).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    have h₁ := sq_lt_sq' (abs_lt.mp hx).1 (abs_lt.mp hx).2
    have h₂ := mul_lt_mul_of_pos_right he hr
    have h₃ := mul_lt_mul_of_pos_right (by linarith only [hc,he] : z.im < r) hy
    linarith only [h₁,h₂,h₃,sq_nonneg (s*r)]
  refine ⟨⟨hi,hd⟩,fun hm => ?_⟩
  have hm' : r-s^2/4*r < |z.im| := hm.2
  rw [abs_of_pos hy] at hm'
  linarith only [he,hc,hm']

theorem narrow (hr : 0 < r) (hs : 0 < s) (hu : s ≤ 1/65536)
    (hx : |z.re| < 8/5*s*r)
    (hy : r-32*s^2*r ≤ z.im) (hy' : z.im ≤ r+64*s^2*r) :
    z ∈ (board r s).band := by
  have hp := mul_pos hs hr
  have hm := mul_pos (sq_pos_of_pos hs) hr
  have hh := mul_le_mul_of_nonneg_right hu hp.le
  refine ⟨near_iff.mpr ⟨by linarith only [hx,hp],abs_lt.mpr ?_⟩,?_,?_⟩
  · constructor <;> linarith only [hy,hy',hp,hh]
  · simpa only [board,Frame.x,along,sub_zero] using hx
  simp only [board,Frame.y,rise,sub_zero]
  exact abs_lt.mpr ⟨by linarith only [hy,hm],by linarith only [hy',hm]⟩

theorem end_range (hr : 0 < r) (hs : 0 < s) (hu : s ≤ 1/65536)
    (he : z ∈ ends r (s^2/4)) : |z.re| < 8/5*s*r := by
  have hy : r-s^2/4*r < |z.im| := he.2
  have h₁ := mul_pos hs hr
  have hp : 0 < r-s^2/4*r := by
    linarith only [mul_le_mul_of_nonneg_right hu h₁.le,mul_le_mul_of_nonneg_right hu hr.le,hr]
  have h₂ := (sq_lt_sq₀ hp.le (abs_nonneg z.im)).mpr hy
  rw [sq_abs] at h₂
  have h₃ := (sq_lt_sq₀ (norm_nonneg _) hr.le).mpr (disk.mp he.1)
  rw [Complex.sq_norm,Complex.normSq_apply] at h₃
  rw [← sq_lt_sq₀ (abs_nonneg z.re) (by positivity : 0 ≤ 8/5*s*r),sq_abs]
  linarith only [h₂,h₃,sq_nonneg (s*r),sq_nonneg (s^2*r)]

theorem advance (hr : 0 < r) (hs : 0 < s) (hu : s ≤ 1/65536)
    (hl : 7*s ≤ l) (hm : Submodular S) (he : ExteriorMonotone S) :
    toll S (patch r l) (start r l s) (first r l s) ≤ (board r s).reading S := by
  refine move hm he (window_patch ..) (window_start ..) (window_first ..)
    (sdiff_subset.trans inter_subset_left) (first_in_patch hr hs hu hl) measurable_const
    (fun _ => near hr hs hu hl) (enter hr hs hu hl) ?_ ?_
  · exact disjoint_left.mpr fun _ hz hw =>
      hw.elim (fun hp => hp.2 hz.1.1) fun hp => hp.2 hz
  rintro z ⟨ha,hb⟩
  have hp := ha.resolve_left fun h₁ => hb h₁.1
  by_contra hn
  rcases lt_or_ge ((board r s).y z) ((board r s).graph ((board r s).x z)) with hw|hw
  · exact hb (enter hr hs hu hl ⟨⟨hp.1,hw⟩,hn⟩)
  exact hp.2 ⟨⟨hp.1,hw⟩,hn⟩

end Center

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening
end
