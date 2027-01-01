module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Calibration.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Shift.Reverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Measure the second term in the frame of its magnetic point. The uniform comparison of the two radial prices is made only after translating back. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Calibration

open Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (Window)
open Asymmetric (Decay vacuum)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {G : Primitive.Control}
    {A B M a q p D l m e K C δ R u v σ d H : ℝ} {w : Window} {c : Point 2}
    {z : Site} {f g ω : Point 2 → ℝ}
open Source.Cloud (leg)
open Source.Insertion (cov)
variable {r T U V X L : ℝ}
open Equator.Quiet.Profile.Price (Paid)
variable {b W k n : ℝ} {S : Shell F.ν B G}

open Kernel.Joint (pull)

theorem exchange (hν : IsFreeBoundaryState betaChi F.ν)
    (hρ : 0 < F.ρ) (hx : IsBoundedObservable F.A)
    (h : OneSide F w B σ K C δ a l) (ha : 1 ≤ A) (hf : PositiveSource f B)
    (hd : Decay σ A c f) (hk : ‖F.position z‖ ∈ Icc (10^10:ℝ) (4*w.L))
    (hh : 1 ≤ H) (h₀ : |F.correction 1 0 ω| ≤ H*a) (hz : |F.correction 1 z ω| ≤ H*a)
    (hu : u ∈ Icc l w.u) :
    ‖F.position z‖*(depth (F.position z-c))^(-(17/4:ℝ))*
        |cov F f (leg F a u 0 f ω) (F.point (F.position z))| ≤
      K*A^C*H*radial (depth (F.position z-c)) (depth c) ‖F.position z‖ δ := by
  have hl : ‖F.position (-z)‖ = ‖F.position z‖ := by rw [Frame.position_neg,norm_neg]
  have h₁ := Shift.correction F z 0 1 ω
  have h₂ := Shift.correction F z (-z) 1 ω
  rw [zero_add] at h₁
  rw [neg_add_cancel] at h₂
  have he := h A ha (c-F.position z) (pull F z f) (pull F z ω) (Kernel.Joint.source hf F z)
    (Shift.decay hd F z) (-z) (by rwa [hl]) H hh (by rwa [← h₁]) (by rwa [← h₂]) u hu
  have hs : depth (c-F.position z) = depth (F.position z-c) := by unfold depth; rw [norm_sub_rev]
  have ht : depth (F.position (-z)-(c-F.position z)) = depth c := by
    rw [Frame.position_neg,show -F.position z-(c-F.position z) = -c by abel]
    simp only [depth,norm_neg]
  rw [Shift.mark hν hρ hx hf]
  rwa [hl,hs,ht] at he

theorem both (hν : IsFreeBoundaryState betaChi F.ν)
    (hρ : 0 < F.ρ) (hx : IsBoundedObservable F.A)
    (h : OneSide F w B σ K C δ a l) (ha : 1 ≤ A) (hf : PositiveSource f B)
    (hd : Decay σ A c f) (hk : ‖F.position z‖ ∈ Icc (10^10:ℝ) (4*w.L))
    (hh : 1 ≤ H) (h₀ : |F.correction 1 0 ω| ≤ H*a) (hz : |F.correction 1 z ω| ≤ H*a)
    (hu : u ∈ Icc l w.u) (hv : v ∈ Icc l w.u) (hK : 1 ≤ K)
    (hδ : δ ∈ Ioc (0:ℝ) (1/100)) :
    let k := ‖F.position z‖
    let d := depth (F.position z-c)
    k*(depth c)^(-(17/4:ℝ))*|cov F f (F.point 0) (leg F a v z f ω)| ≤
      16*K*A^C*H*price (depth c) d k δ ∧
    k*d^(-(17/4:ℝ))*|cov F f (leg F a u 0 f ω) (F.point (F.position z))| ≤
      16*K*A^C*H*price (depth c) d k δ := by
  intro k d
  have hA := zero_lt_one.trans_le ha
  have hK₀ := zero_lt_one.trans_le hK
  have hH := zero_lt_one.trans_le hh
  have hD : 1 ≤ depth c := le_add_of_nonneg_right (norm_nonneg _)
  have hd' : 1 ≤ d := le_add_of_nonneg_right (norm_nonneg _)
  have hk' : 1 ≤ k := le_trans (by norm_num) hk.1
  have hp : 0 ≤ price (depth c) d k δ := by
    have := zero_lt_one.trans_le hd'
    have := zero_lt_one.trans_le hD
    have := zero_lt_one.trans_le hk'
    unfold price
    positivity
  have hm : 0 ≤ K*A^C*H := by positivity
  have hs : K*A^C*H*(16*price (depth c) d k δ) = 16*K*A^C*H*price (depth c) d k δ := by ring
  exact ⟨(h A ha c f ω hf hd z hk H hh h₀ hz v hv).trans
    ((mul_le_mul_of_nonneg_left ((radial_le hD hd' hk').trans
      (le_mul_of_one_le_left hp (by norm_num : (1:ℝ) ≤ 16))) hm).trans_eq hs),
    (exchange hν hρ hx h ha hf hd hk hh h₀ hz hu).trans
      ((mul_le_mul_of_nonneg_left (swap hD hd' hk' (distance _ _) hδ) hm).trans_eq hs)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Calibration
end
