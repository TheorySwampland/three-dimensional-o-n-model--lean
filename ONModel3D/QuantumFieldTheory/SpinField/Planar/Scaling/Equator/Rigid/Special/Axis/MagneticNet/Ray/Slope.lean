module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Ray.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Dyadic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Four-step schedules bound the initial slope of the physical contact
from below by the strip limit. With the quiet upper bound the slope is saturated. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Ray

open Filter MeasureTheory Set Real StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.PulseWord UniqueCFT.Entropy.PulseWord.Path
open UniqueCFT.Geometry.Wedge (Net)
open UniqueCFT.Entropy.Pulse (planeNet)
open Loop.Time Loop.Time.Lower
open Window.Pulse
open scoped Topology ENNReal

variable {α A z h s : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {N : Net H}

/-- The physical contact may itself serve as the straight price of a trial. -/
theorem raw_of_contact {e : ℝ → ℝ} (hq : OrderedArm fun v => e v / v)
    (hc : ∀ u v : ℝ, 0 < u → 0 < v →
      netContact Ω (planeNet N) (exp s) (u*exp s) (v*exp s) ≤ e u + e v - e (u+v))
    {hh : 0 < h} (ht : Trial Ω N α s z A h hh) : Word.Raw α z e A h hh := by
  intro ε hε
  obtain ⟨G,a,ι,c,d,hg,hl,hr,ha,hf,hcut,hstep⟩ := ht ε hε
  let f := fun p q => (d p q).toReal
  let σ := Rail.speed hh hε.1 (Word.quarter hε)
  have hd : MergeLaw f := hr.mergeLaw_toReal ha hf
  have hext : ∀ u p q v : Path, f p q ≤ f (u ++ p) (q ++ v) :=
    fun _ _ _ _ => ENNReal.toReal_mono (hf _ _) (cut_extension hr ha _ _ _ _)
  have hcuts (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
      f (flats m) (flats n) ≤ e (4*h*m) + e (4*h*n) - e (4*h*m + 4*h*n) :=
    (hcut m n hm hn).trans (hc _ _ (by positivity) (by positivity))
  have hm := Word.motion hd hstep (a.correction_flat σ) hext hcuts hh
  refine ⟨f,a.correction σ,G,a,hd,hstep.full,Word.growth hh hε hq hm (a.original σ),
    a.correction_flat σ,?_,hext,a.original σ,hl,hg⟩
  intro m hm
  have h₁ := hcuts 1 m (by decide) hm
  rw [Nat.cast_one,mul_one,mul_right_comm 4 h (m:ℝ),
    show 4*h + 4*m*h = 4*((m:ℝ)+1)*h by ring] at h₁
  exact h₁

/-- All dyadic schedules together place the strip limit below the initial slope. -/
theorem slope_lower {g : ℝ} (ha : α ∈ Ioo (0:ℝ) (1/64)) (hA : 0 ≤ A)
    (hd : ArmLaw (netContact Ω (planeNet (Scale.units N s)) 1) g)
    (ht : ∀ n : ℕ, ∀ hh : 0 < (1/2:ℝ)^n, (1/2:ℝ)^n ≤ 1/128 → Trial Ω N α s z A ((1/2:ℝ)^n) hh) :
    z ≤ armSlope (netContact Ω (planeNet (Scale.units N s)) 1) := by
  let d := netContact Ω (planeNet (Scale.units N s)) 1
  let e := armLimit d
  have hq : OrderedArm fun v => e v / v :=
    OrderedArm.of_concave hd.limit_zero hd.limit_mono hd.limit_concave
  have hc (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
      netContact Ω (planeNet N) (exp s) (u*exp s) (v*exp s) ≤ e u + e v - e (u+v) := by
    rw [← Scale.contact N Ω s hu hv]
    exact (hd.defect hu.le hv.le).le
  let B := max |z| (5*(196608*A))
  have hB : 0 ≤ B := (abs_nonneg z).trans (le_max_left _ _)
  obtain ⟨C,_,hdy⟩ := dyadic (show (0:ℝ) < 1/128 by norm_num)
  have hb := hdy hB ((le_abs_self z).trans (le_max_left _ _)) hq.nonneg hq.secant (by
    intro n h hn
    have hp : 0 < h := by unfold h; positivity
    have hstep := (Word.step_of_raw ha ⟨hp,hn⟩ hA (raw_of_contact hq hc (ht n hp hn))).bound ha
      ⟨hp,hn⟩ (by positivity) (fun u hu => hd.limit_nonneg hu.le)
    exact hstep.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (rpow_nonneg hp.le _))))
  have hl : Tendsto (fun v : ℝ => armSlope d + C*B*v^(1/8:ℝ)) (𝓝[>] 0) (𝓝 (armSlope d)) := by
    have hr := ((continuous_id.rpow_const fun _ => .inr (by norm_num : (0:ℝ) ≤ 1/8)).tendsto
      (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    simpa only [id_eq,zero_rpow (by norm_num : (1/8:ℝ) ≠ 0),mul_zero,add_zero] using
      (hr.const_mul (C*B)).const_add (armSlope d)
  refine ge_of_tendsto hl ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with v hv
  linarith only [hb v hv,hd.ratio_le_slope hv.1]

theorem slope_eq (ha : α ∈ Ioo (0:ℝ) (1/64)) (hA : 0 ≤ A)
    (hd : ArmLaw (netContact Ω (planeNet (Scale.units N s)) 1) z)
    (ht : ∀ n : ℕ, ∀ hh : 0 < (1/2:ℝ)^n, (1/2:ℝ)^n ≤ 1/128 → Trial Ω N α s z A ((1/2:ℝ)^n) hh) :
    armSlope (netContact Ω (planeNet (Scale.units N s)) 1) = z :=
  le_antisymm hd.slope_bound (slope_lower ha hA hd ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Ray
