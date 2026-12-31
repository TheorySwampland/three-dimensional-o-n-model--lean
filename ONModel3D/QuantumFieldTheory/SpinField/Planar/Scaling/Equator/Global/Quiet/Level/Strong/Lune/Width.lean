module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Lune.Depth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Lune.Nesting
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Opening.Slit
import Mathlib.Tactic.Linarith

/-! The three choices of exact duality can be made at
one common width for almost every angular radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Lune

open Set Real Metric
open Loop (patch)
open Refined.Latitude (belt widths)
open Refined.Table (annulus innerRadius outerRadius)
open Corner.Shape (radius radius_pos radius_strict)
open Physical (thickness)
open scoped Pointwise

variable {θ r s t e b w h l a : ℝ} {z : ℝ × ℝ} {x y : ℂ}

open Strong.Opening (Nested sides rest unread)
open Loop.Time Filter MeasureTheory

def smallWidth := Ioo (0:ℝ) (1/1000000)
def reach (b r : ℝ) := 100*b*(1-r)

theorem reach_bounds (hb : b ∈ smallWidth) (hr : r ∈ widths) :
    40*b ≤ reach b r ∧ reach b r ≤ 60*b := by
  have hl := mul_le_mul_of_nonneg_left hr.1.le hb.1.le
  have hu := mul_le_mul_of_nonneg_left hr.2.le hb.1.le
  unfold reach
  constructor <;> linarith only [hb.1,hl,hu]

theorem reach_anti (hb : b ∈ smallWidth) : StrictAntiOn (reach b) widths :=
  fun _ _ _ _ h => mul_lt_mul_of_pos_left (sub_lt_sub_left h _) (mul_pos (by norm_num) hb.1)

theorem point (hz : z ∈ patch) : ∃ x ∈ overlap z, |x.re| = 1/120 := by
  let y := orbit z • Complex.I
  let x := (↑(1/120 : ℝ) : ℂ)+y
  have hx : |x.re| = 1/120 := by
    norm_num [x,y,Complex.smul_re]
  have hn := abs_norm_sub_norm_le x y
  rw [show x-y = ↑(1/120:ℝ) by exact add_sub_cancel_right _ _,
    Complex.norm_real,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/120)] at hn
  have he : ‖y‖ = orbit z := by
    rw [show y = orbit z • Complex.I from rfl,norm_smul,Complex.norm_I,mul_one,
      Real.norm_of_nonneg (orbit_pos hz).le]
  rw [he] at hn
  refine ⟨x,near hz (annulus_mem.mpr ?_) (by rw [hx]; norm_num),hx⟩
  rw [lower_eq hz,upper_eq hz]
  constructor <;> linarith only [(abs_le.mp hn).1,(abs_le.mp hn).2,length_ge hz]

theorem nested_sides (ht : θ ∈ belt) (hb : b ∈ smallWidth) :
    Nested widths (-(8*b)) (-(4*b))
      (fun r v => sides (overlap (θ,r)) Complex.re (-v)) where
  bounded r hr _ _ := ((crossed (z := (θ,r)) ⟨ht,hr⟩).first_bounded).subset
    (inter_subset_left.trans inter_subset_left)
  opened r hr _ _ := by
    have c := crossed (z := (θ,r)) ⟨ht,hr⟩
    exact Strong.Opening.sides_open (c.first.inter c.last) Complex.continuous_re
  point r hr u hu := by
    obtain ⟨x,hx,hy⟩ := point (z := (θ,r)) ⟨ht,hr⟩
    exact ⟨x,hx,show -u < |x.re| by linarith only [hy,hb.2,hu.1]⟩
  mono r _ _ _ _ _ h _ hz := ⟨hz.1,(neg_le_neg h).trans_lt hz.2⟩
  inside r hr s hs h u _ v _ hw x hx := by
    have hh : closure (sides (overlap (θ,r)) Complex.re (-u)) ⊆ {y : ℂ | -u ≤ |y.re|} :=
      closure_minimal (fun x hz => (show -u < |x.re| from hz.2).le) (isClosed_le continuous_const Complex.continuous_re.abs)
    exact ⟨overlap_grows ht hr hs h (closure_mono inter_subset_left hx),
      (neg_lt_neg hw).trans_le (hh hx)⟩

open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.PulseWord.Algebra (Vacuum Cyclic chargeAt join)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {X : H} {T C : ℝ}

local notation "𝓜" => planeNet G.net

variable [TopologicalSpace.SeparableSpace H] {τ : ℕ → ℝ} {V : Filter Light.Index}

theorem width (q : Lower.Source G τ V) (ht : θ ∈ belt) (hb : b ∈ smallWidth) :
    ∀ᵐ r : ℝ, r ∈ widths → ∃ w ∈ Ioo (4*b) (8*b),
      DualAt 𝓜 (sides (overlap (θ,r)) Complex.re w) ∧
      DualAt 𝓜 (rest (depth (θ,r)) (fun x => |x.re|) w) ∧
      DualAt 𝓜 (unread (depth (θ,r)) (fun x => |x.re|) b w (reach b r)) := by
  refine Strong.Opening.common_width (D := fun r u => sides (overlap (θ,r)) Complex.re u)
    (B := fun r u => rest (depth (θ,r)) (fun x => |x.re|) u)
    (C := fun r u => unread (depth (θ,r)) (fun x => |x.re|) b u (reach b r))
    q (by linarith only [hb.1] : 4*b < 8*b) (nested_sides ht hb)
    ((rises ht).rest_nested Complex.continuous_re.abs ?_)
    ((rises ht).unread_nested Complex.continuous_re.abs (reach_anti hb) ?_)
  · intro r hr
    obtain ⟨x,hx,hy⟩ := point (z := (θ,r)) ⟨ht,hr⟩
    exact ⟨x,depth_pos.mpr (inside (z := (θ,r)) ⟨ht,hr⟩ hx),by linarith only [hy,hb.2]⟩
  intro r hr
  obtain ⟨x,hx,hy⟩ := point (z := (θ,r)) ⟨ht,hr⟩
  exact ⟨x,depth_pos.mpr (inside (z := (θ,r)) ⟨ht,hr⟩ hx),
    by linarith only [hy,hb.2,(reach_bounds hb hr).2]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Lune
end
