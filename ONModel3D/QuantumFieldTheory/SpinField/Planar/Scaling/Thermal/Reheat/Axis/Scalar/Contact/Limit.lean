module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Anchor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Distance
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Eliminate the common signal using an ordinary spin average.
The two remote sites are held at physical distances r and 1.
The ratio of the two lattice radii tends to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Equator.Window.Ramp.Budget.Trial
open Equator.Window.Ramp.Budget.Trial.Relay (reading alignedMean offset)
open Equator.Window.Ramp.Budget.Plan.Scale (leg)
open Equator.Rigid (line)
open NonGaussian.Harmonic.Pair (axisPoint)
open Stress (position)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

private theorem cancel {f g p q c h x y : ℕ → ℝ} {u v B : ℝ}
    (hp : Tendsto p atTop (𝓝 u)) (hq : Tendsto q atTop (𝓝 v))
    (hf : Tendsto (fun n => f n - c n*x n) atTop (𝓝 0))
    (hg : Tendsto (fun n => g n - c n*y n) atTop (𝓝 0))
    (hx : Tendsto (fun n => p n - h n*x n) atTop (𝓝 0))
    (hy : Tendsto (fun n => q n - h n*y n) atTop (𝓝 0))
    (hcx : ∀ᶠ n in atTop, |c n*x n| ≤ B)
    (hcy : ∀ᶠ n in atTop, |c n*y n| ≤ B) :
    Tendsto (fun n => v*f n - u*g n) atTop (𝓝 0) := by
  have hr : Tendsto (fun n => u - h n*x n) atTop (𝓝 0) := by
    have ht := ((tendsto_const_nhds (x := u)).sub hp).add hx
    rw [sub_self,add_zero] at ht
    exact ht.congr fun _ => by ring
  have hs : Tendsto (fun n => v - h n*y n) atTop (𝓝 0) := by
    have ht := ((tendsto_const_nhds (x := v)).sub hq).add hy
    rw [sub_self,add_zero] at ht
    exact ht.congr fun _ => by ring
  have ht := (((hf.const_mul v).sub (hg.const_mul u)).add
    (bdd_le_mul_tendsto_zero' B hcx hs)).sub (bdd_le_mul_tendsto_zero' B hcy hr)
  simp only [mul_zero,sub_zero,add_zero] at ht
  exact ht.congr fun _ => by ring

variable {S : LatticeFamily} {P : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Length.Band}
    {l d : ℕ → ℕ} {r : ℝ} {y v : ℕ → Site}

private def inner (b : Length.Band) (d : ℕ) (G : Ω → SpinSpace 2) :=
  alignedMean b (move 0 (box d)) G

private theorem relative_test {G : ℕ → Ω → SpinSpace 2} {K B R α : ℝ}
    (hK : 1 ≤ K) (hR : 0 ≤ R) (hα : 0 < α)
    (hl : Tendsto (fun i => (l i : ℝ) / d i) atTop (𝓝 0))
    (he : ∀ᶠ i in atTop,
      let t := leg (XY.freeState (b i)) (d i)
      let c := inner (b i) (d i) (G i)
      let Y := outer (b i) (l i) (d i) 0 (y i)
      (z i).val*t ≤ B ∧ |Y| ≤ K*t ∧ |c| ≤ K*R*t ∧
        |mixed (b i) (G i) 0 (y i) - c*Y| ≤ K*R*t^2*saving α (l i) (d i)) :
    let c := fun i => (z i).val * inner (b i) (d i) (G i)
    let Y := fun i => (z i).val * outer (b i) (l i) (d i) 0 (y i)
    Tendsto (fun i => (z i).val^2 * mixed (b i) (G i) 0 (y i) - c i*Y i)
      atTop (𝓝 0) ∧ (∀ᶠ i in atTop, |c i*Y i| ≤ K^2*R*B^2) := by
  intro c Y
  have hp := zero_le_one.trans hK
  constructor
  · have ht := (hl.rpow_const_nhds_zero hα).const_mul (K*R*B^2)
    rw [mul_zero] at ht
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ ht
    filter_upwards [he] with i hi
    obtain ⟨h₁,_,_,h₂⟩ := hi
    have hz := (z i).property
    have hk := Infrared.Panel.White.Wired.leg_pos (b i) (d i)
    have hsq := pow_le_pow_left₀ (mul_nonneg hz.le hk.le) h₁ 2
    dsimp only [c,Y,Function.comp_apply]
    rw [mul_mul_mul_comm (z i).val,← sq,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)).trans ?_
    exact (le_of_eq (by unfold saving; ring)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq (mul_nonneg hp hR)) (saving_nonneg α (l i) (d i)))
  · filter_upwards [he] with i hi
    obtain ⟨h₁,h₂,h₃,_⟩ := hi
    have hz := (z i).property
    have hk := Infrared.Panel.White.Wired.leg_pos (b i) (d i)
    have hsq := pow_le_pow_left₀ (mul_nonneg hz.le hk.le) h₁ 2
    dsimp only [c,Y]
    rw [mul_mul_mul_comm (z i).val,← sq,abs_mul,abs_of_nonneg (sq_nonneg _),abs_mul]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul h₃ h₂ (abs_nonneg _) (by positivity)) (sq_nonneg _)).trans ?_
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ K^2*R))

/-- A shrinking, covariant local test with bounded relative energy
pairs with every fixed axial point in the same proportion as the
ordinary magnetic field. No limit of the coefficient is needed. -/
theorem relative_limit (h : Realization S b a z P) (hS : IsRawField S)
    (hr : 0 < r)
    (hy : Tendsto (fun i => position (a i) (y i)) atTop (𝓝 (axisPoint r)))
    (hv : Tendsto (fun i => position (a i) (v i)) atTop (𝓝 (axisPoint 1)))
    (hl : Tendsto (fun i => (a i).val * l i) atTop (𝓝 0))
    {G : ℕ → Ω → SpinSpace 2} {R : ℝ} (hR : 0 ≤ R)
    (hG : ∀ᶠ i in atTop, 1 ≤ l i ∧ Inside (b i) (move 0 (box (l i))) (G i) 0
      (R * leg (XY.freeState (b i)) (l i))) :
    Tendsto (fun i => line P 1 * ((z i).val^2 * mixed (b i) (G i) 0 (y i)) -
      line P r * ((z i).val^2 * mixed (b i) (G i) 0 (v i))) atTop (𝓝 0) := by
  obtain ⟨L,K,α,hL,hK,hα,hf⟩ := factor
  obtain ⟨d,B,_,ht,he⟩ := distance h hS hr hy hv hl
  obtain ⟨A,hA,ha⟩ := anchor_square
  let H (i : ℕ) := reading (offset 0 (l i)) 1
  have hH : ∀ᶠ i in atTop, Inside (b i) (move 0 (box (l i))) (H i) 0
      (A * leg (XY.freeState (b i)) (l i)) := by
    filter_upwards [he L,hG] with i hi hgi
    have hd := (Nat.le_mul_of_pos_left (l i) (show 0 < L by omega)).trans hi.2.1
    have hm : (8:ℝ) * l i * m (b i) ≤ 1 := by
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr hd) (by norm_num)) (m_nonneg (Length.in_band (b i).property))).trans hi.2.2.1
    refine ⟨Relay.continuous_reading _ _,Relay.covariant_reading _ _,?_,
      mul_nonneg (zero_le_one.trans hA) (Infrared.Panel.White.Wired.leg_pos _ _).le,
      ha _ _ hgi.1 hm⟩
    intro σ τ hs
    exact congrArg (fun v : SpinSpace 2 => v 0) (Relay.reading_congr
      (fun x hx => hs x (Relay.offset_subset 0 (l i) hx)) 1)
  have bound (w : ℕ → Site) (hw : ∀ᶠ i in atTop, distant (d i) (w i))
      (Q : ℕ → Ω → SpinSpace 2) (N : ℝ) (hN : 0 ≤ N)
      (hQ : ∀ᶠ i in atTop, Inside (b i) (move 0 (box (l i))) (Q i) 0
        (N * leg (XY.freeState (b i)) (l i))) :
      let c := fun i => (z i).val * inner (b i) (d i) (Q i)
      let Y := fun i => (z i).val * outer (b i) (l i) (d i) 0 (w i)
      Tendsto (fun i => (z i).val^2 * mixed (b i) (Q i) 0 (w i) - c i*Y i)
        atTop (𝓝 0) ∧ (∀ᶠ i in atTop, |c i*Y i| ≤ K^2*N*B^2) := by
    refine relative_test hK hN hα ht ?_
    filter_upwards [he L,hG,hw,hQ] with i hi hgi hwi hqi
    obtain ⟨_,hd,hm,hb,_⟩ := hi
    obtain ⟨hu,hp⟩ := hf (b i) (l i) (d i) hgi.1 hd hm 0 (w i) hwi
    exact ⟨hb,hu,hp (Q i) N hN hqi⟩
  have h₁ : ∀ᶠ i in atTop, distant (d i) (y i) := (he L).mono fun _ hi => hi.2.2.2.2.1
  have h₂ : ∀ᶠ i in atTop, distant (d i) (v i) := (he L).mono fun _ hi => hi.2.2.2.2.2
  have h₃ := bound y h₁ G R hR (hG.mono fun _ hi => hi.2)
  have h₄ := bound v h₂ G R hR (hG.mono fun _ hi => hi.2)
  exact cancel (anchor_limit h hS hr l y hl hy) (anchor_limit h hS one_pos l v hl hv)
    h₃.1 h₄.1 (bound y h₁ H A (zero_le_one.trans hA) hH).1
    (bound v h₂ H A (zero_le_one.trans hA) hH).1 h₃.2 h₄.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact
end
