module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Long.Display
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Long.Seed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Turn.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Chord.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Price one advancement by the forward and reverse pivot
readings and the whole raised patch on its reference equator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Long

open Set Real Metric Biarc Loop.Time
open Strong.Hinge (arc Paid)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {G : Ground H} {ξ : ℝ → H} {T : ℝ} {τ : ℕ → ℝ} {V : Filter Light.Index}
    {c a s p m w r C u b v : ℝ}

local notation "𝓜" => planeNet G.net

theorem Size.pay (h : Size c a s w p m) (q : Lower.Source G τ V) (hx : Vacuum (ξ T))
    (hr : Corner.Rotations G ξ) (hl : Disk.Rotation.Line G ξ) (hc : Corner.Circles G)
    (hC : 0 ≤ C) (hu : Pivot.Uniform (ξ T) 𝓜 C)
    (ht : Paid (ξ T) 𝓜 (p/2) (4*w) 0 u)
    (hp : Paid (ξ T) 𝓜 (radius a s) w 0 b)
    (he : Orbit.Turn.pricePair (1/10^16) w (1000*m) u C b ≤ ENNReal.ofReal v)
    (hj : r ∈ Ico (start c a s+10^7*p) (stop c a s)) :
    Increment (ξ T) 𝓜 (room c a s) (profile (start c a s) r w m)
      (profile (start c a s) (r+p) w m) (ENNReal.ofReal v) := by
  obtain ⟨f,k,hf,hk⟩ := h.sites hj
  obtain ⟨hi,hk'⟩ := h.disks hj hf hk
  obtain ⟨o,ho,ho'⟩ := h.equatorial
  have m₀ : Seamless 𝓜 := ⟨q.planar,q.circles⟩
  have hR := rim m₀ hr c (a+3*s/4) (-(3*s/4)) (3*s/4)
  have ht' : 0 < 100*radius a s := mul_pos (by norm_num) h.positive
  have hm := exterior_matrix m₀ hc q.unit
    (show IsOpen (ball (c:ℂ) (100*radius a s)) from isOpen_ball) isBounded_ball
    ⟨_,mem_ball_self ht'⟩
  refine increment (opened _ _ _) hR ?_
  change Strong.Opening.frameCharge _ _ _ _ (added c a s p m w r) ≤ _
  rw [← h.trace]
  refine le_trans (Orbit.Turn.pair (h.connect hf hk) (h.station hf) (h.station hk)
    q hx hr hl (Strong.Chord.cyclic q hc) hC hu
    (show (1/10^16:ℝ) ∈ Icc (0:ℝ) (1/10^16) by norm_num)
    (by linarith only [h.flat]) h.thickness (by linarith only [h.narrow,h.small])
    ht (test_open _ _ _ _ _ _ _) (opened _ _ _) isOpen_ball isOpen_ball
    hR (Refined.Cell.disk m₀ _ ht') (h.rim_test m₀ hr r) hi hk' ?_ h.outer_room
    (ball_subset_ball (by linarith only [h.positive])) ?_ isBounded_ball
    (h.other _ _) (h.push _ _) hm ?_ ho.anchor ho' (h.total ho hj) hp) he
  · rw [h.trace]
    exact sdiff_subset.trans inter_subset_right
  · rw [h.trace]
    exact disjoint_left.mpr fun _ hz hy => hy.2 (subset_closure hz)
  rw [ho.equator]
  exact fun z hz => mem_below.mpr (.inl ((stereo_sign z).mpr hz.1))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Long
end
