module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Weak.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Weak.Vacuum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At weak field the logarithmic length change vanishes and the full kernel tends to its vacuum. The estimates are uniform over the punctured plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong.Weak

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource Edge)
open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.Foundation (Point)
open Stress.Fixed (Observable)
open Cloud (Route time leg)
open scoped Topology
open Cloud (compactPair)
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (cut_zero cut_one cut_mem)
open Equator.Quiet.Profile.Primitive (Control)
open QFTInfra.Foundation (radius)
open Stress.Geometry (radius_pos)
open Motion (LengthPair)
open Motion (unitField roundLog)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {F : ℕ → Frame} {a r x l : ℕ → ℝ} {φ : ℝ → ℝ} {H C : ℝ}

    {f g ω : Point 2 → ℝ} {y : Point 2} {M s d b σ R K J : ℝ}
    {N m : ℕ} {z : ℕ → Site}
variable {D V U v t B L ε : ℝ} {j : Site} {n : ℕ} {c : Control} {S : Frame.Shell ν ceiling c}
variable {k p q : ℕ} {η T : ℝ} {P : LengthPair}
variable {w : Point 2 → ℝ}

theorem result (h : Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (time F) (Reference.reading F a))
    (hρ : ∀ i, (F i).ρ = l i ^ 2)
    (h₀ : ∀ᶠ i in u, (∫ σ, (F i).A σ ∂(F i).ν.toMeasure) = 0)
    (hU : ∀ x y, x ≠ y → A.H 2 ![none,none] ![x,y] = vacuum U (y-x))
    (hd : d ∈ Icc 2 3) (hd' : Deformation.Drift φ)
    (hc : Dilates (Optics.result A φ d))
    (S : Frame.Shell ν ceiling c) (hJ : 0 < J) (hh : Near.Bound S 1 J U A φ) :
    let K := constantKernel (unitField (Optics.result A φ d) d)
    (∀ x ≠ 0, Tendsto (fun T => K T x) (𝓝[>] 0) (𝓝 (vacuum U x))) ∧
    ∃ C η : ℝ, 0 < η ∧ ∀ᶠ T in 𝓝[>] (0 : ℝ), ∀ x ≠ 0,
      |K T x - vacuum U x| ≤ C * contactWeight η (radius x) := by
  intro K
  obtain ⟨D,B,hD,hB,hb⟩ := disturbance h A hd hd' S hJ hh
  have hd₀ : 0 < d := by linarith only [hd.1]
  have he := loss_limit d S.small.1
  have ht : ∀ᶠ T in 𝓝[>] (0:ℝ), T ∈ Ioc 0 1 := Ioc_mem_nhdsGT one_pos
  constructor
  · intro x hx
    obtain ⟨p,z,hp,hz,hz',_,_,hchart⟩ := pivot (U := U) A hc hd₀ hx
    have ht₀ := central_limit h A hρ h₀ hU hd p hz'
    let Y (T : ℝ) := observed A φ d T p z
    have hi : Tendsto (fun T => Y T (-(log T/d))-Y T 0) (𝓝[>] 0) (𝓝 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      have ht' := (he.const_mul D).mul_const (shape (S.η/2) (radius z))
      rw [mul_zero,zero_mul] at ht'
      exact squeeze_zero' (.of_forall fun _ => abs_nonneg _)
        (ht.mono fun T hT => (hb T hT p hp z hz' hz).2) ht'
    have hj := (hi.add (ht₀.sub_const (vacuum U z))).const_mul ((radius z/radius x)^6)
    rw [sub_self,zero_add,mul_zero] at hj
    rw [← tendsto_sub_nhds_zero_iff]
    refine hj.congr' ?_
    filter_upwards [ht] with T hT
    change _ * (Y T _ - Y T 0 + (Y T 0 - vacuum U z)) = K T x - vacuum U x
    rw [sub_add_sub_cancel]
    exact (hchart T hT.1).symm
  have hη : S.η/2 ∈ Ioc (0:ℝ) 1 := ⟨half_pos S.small.1,by linarith only [S.small.2]⟩
  refine ⟨(D+B)*2^12,S.η/2,hη.1,?_⟩
  filter_upwards [ht,he.eventually_le_const one_pos] with T hT he'
  intro x hx
  obtain ⟨p,z,hp,hz,hz',hr,hs,hchart⟩ := pivot (U := U) A hc hd₀ hx
  obtain ⟨ha,hw⟩ := hb T hT p hp z hz' hz
  have hp' := radius_pos hz'
  have h₁ : shape S.η (radius z) ≤ shape (S.η/2) (radius z) := by
    rcases le_total (radius z) 1 with h₁|h₁
    · exact max_le_max le_rfl (rpow_le_rpow_of_exponent_ge hp' h₁ (by linarith only [S.small.1]))
    rw [shape_large (by linarith only [S.small.2] : S.η ≤ 1) h₁]
    exact shape_ge ..
  let Y := observed A φ d T p z
  have hy : |Y (-(log T/d))-vacuum U z| ≤ (D+B)*shape (S.η/2) (radius z) := by
    refine (abs_sub_le _ (Y 0) _).trans ?_
    rw [add_mul]
    exact add_le_add (hw.trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hD.le he') (zero_le_one.trans (shape_ge ..))))
      (ha.trans (mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans hB)))
  unfold K
  rw [hchart T hT.1,abs_mul,abs_of_nonneg (pow_nonneg
    (div_nonneg hp'.le (radius_pos hx).le) 6)]
  refine (mul_le_mul_of_nonneg_left hy (by have := radius_pos hx; positivity)).trans ?_
  rw [mul_left_comm,mul_assoc (D+B)]
  exact mul_le_mul_of_nonneg_left (move_weight hη (radius_pos hx) hp' hz hr hs) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong.Weak
end
