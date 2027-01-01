module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Compare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fix the radius threshold and the constant before choosing a scene, field or direction. -/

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
    {A B C D H J K L M N P R T U a b d k p q s u v w ε : ℝ}

def Macroscopic (ν : ProbabilityMeasure (SpinConfiguration 2)) (B C E T : ℝ) :=
  ∀ {F : Frame}, F.ν = ν → T ≤ exp F.t →
    ∀ {R}, T ≤ R → ∀ {z f X Y H M P}, Core F R z f X Y B C H M P →
      |F.mean f (X * F.mask (Outer.hole R) z f (shift z Y))| ≤ E*M*P*R^(-(1/2:ℝ))

theorem large (hν : IsFreeBoundaryState betaChi ν) (B : ℝ) (hc : 1 ≤ C) :
    ∃ E > (0:ℝ), ∃ T ≥ (1:ℝ), Macroscopic ν B C E T := by
  obtain ⟨p,hp,W,hw,n,m,hn,hr⟩ := Center.remote hν
  obtain ⟨D,v,hd⟩ := Shield.packing ν
  obtain ⟨A,ha⟩ := Price.rate
  let U := 20000*(n:ℝ)
  let T := max (max (m:ℝ) ((v:ℝ)*10^5)) (U^2)
  have hu : 1 ≤ U := by
    unfold U
    linarith only [show (1:ℝ) ≤ n by exact_mod_cast hn]
  have ht : U^2 ≤ T := le_max_right ..
  have hd' := hd.pos
  have ha' := ha.pos
  refine ⟨Center.total*D*A*C + W*20000^p,by have := Center.total_pos; positivity,
    T,(one_le_pow₀ hu).trans ht,?_⟩
  intro F hF h₁ R h₂ z f X Y H M P h
  have hm : (m:ℝ) ≤ exp F.t := le_trans (le_max_of_le_left (le_max_left ..)) h₁
  have hv : v ≤ Center.pin F := by
    have hi : (v:ℝ)*10^5 ≤ exp F.t := le_trans (le_max_of_le_left (le_max_right ..)) h₁
    have hj : (v:ℝ) ≤ exp F.t/10^5 := by linarith only [hi]
    exact Nat.cast_le (α := ℝ) |>.mp (hj.trans (Nat.le_ceil _))
  obtain ⟨B₀,L,hc'⟩ := h.center
  have e : Center.Chain F (Outer.field F R z f) X Y z B₀ M (F.mass f) L P p W D R U n m v :=
    ⟨hc',h.distant,h.law,by rwa [hF],hd,hp,hw,h.placement.norm,
      ⟨h.placement.length,le_trans (by norm_num) h.placement.radius,h.placement.smooth,
       le_rfl,hu,hm⟩,hv⟩
  refine h.compare e ha hc ?_
  rw [← sqrt_eq_rpow]
  exact Real.le_sqrt_of_sq_le (ht.trans h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far
end
