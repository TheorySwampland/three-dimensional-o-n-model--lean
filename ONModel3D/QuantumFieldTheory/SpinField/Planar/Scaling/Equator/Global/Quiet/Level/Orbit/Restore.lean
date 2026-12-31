module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Tips
import UniqueCFT.Conformal.WordVacuum
import UniqueCFT.Entropy.Pulse.Transport
import Mathlib.Tactic.Linarith

/-! Restore the two removed chips one at a time. In the chart
at the other pole the first removal is invisible in the tip frame. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit

open Set Metric Loop.Time
open Strong.Hinge (Paid)
open Pivot (keep keep_open Pin swing swing_open)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {T : ℝ} {τ : ℕ → ℝ} {V : Filter Light.Index}
    {R U Y : Set ℂ} {t g s b : ℝ}

local notation "𝓜" => planeNet G.net

theorem first_tip [TopologicalSpace.SeparableSpace H] (p : Pin 0 t s g)
    (q : Lower.Source G τ V) (v : Vacuum (ξ T)) (hr : Corner.Rotations G ξ)
    (hc : ∀ M, IsOpen M → Set.Nonempty M → Cyclic (𝓜 M) G.vacuum)
    (ho : IsOpen R) (hd : Disjoint R Y)
    (he : R ∩ ball 0 (2*s) = swing bottom t ∩ ball 0 (2*s))
    (hf : Disjoint Y (ball 0 (2*s))) (hp : Paid (ξ T) 𝓜 (s/2) (4*g) 0 b)
    (hi : R \ closure (Pivot.cone s g) ⊆ U) (hl : U ⊆ R) :
    chargeAt (ξ T) (𝓜 U) (𝓜 R) (𝓜 Y) ≤ ENNReal.ofReal b := by
  have m : Seamless 𝓜 := ⟨q.planar,q.circles⟩
  have c := p.chip m hr
  have hk := q.planar.spatial_test (q.circles 1 one_pos) hc (c.side.inter c.hole)
    (c.bounded.subset c.inside)
  rw [bottom_arc,Pivot.swing_arc] at he
  have hh := p.display
  rw [neg_zero] at hh
  refine (c.restore q v (UniqueCFT.Entropy.PulseWord.Algebra.vacuum q.unit) hk ho hd hf he hi hl).trans ?_
  simpa only [neg_zero] using hp _ _ _ hh

theorem restore [TopologicalSpace.SeparableSpace H] (p : Pin 0 t s g)
    (q : Lower.Source G τ V) (v : Vacuum (ξ T)) (hr : Corner.Rotations G ξ)
    (hg : Disk.Great G ξ) (hc : ∀ M, IsOpen M → Set.Nonempty M → Cyclic (𝓜 M) G.vacuum)
    (ho : IsOpen R) (hy : IsOpen Y) (hd : Disjoint R Y)
    (he : R ∩ ball 0 (2*s) = swing bottom t ∩ ball 0 (2*s))
    (hi : (J '' R) ∩ ball 0 (2*s) = swing bottom t ∩ ball 0 (2*s))
    (hf : Disjoint Y (ball 0 (2*s))) (hf' : Disjoint (J '' Y) (ball 0 (2*s)))
    (hp : Paid (ξ T) 𝓜 (s/2) (4*g) 0 b) :
    chargeAt (ξ T) (𝓜 (keep R roof (tips s g))) (𝓜 R) (𝓜 Y) ≤
      ENNReal.ofReal b + ENNReal.ofReal b := by
  have h₀ : 0 ∈ ball (0:ℂ) (2*s) := mem_ball_self (mul_pos two_pos p.size.1)
  have hn : 0 ∉ R := by
    intro h
    have hm := he.subset ⟨h,h₀⟩
    have hu : (Pivot.spin (-t) 0).im < 0 := hm.1
    simp [Pivot.spin] at hu
  have hyn : 0 ∉ Y := fun h => disjoint_left.mp hf h h₀
  let K := keep R roof (Pivot.cone s g)
  let L := keep R roof (tips s g)
  have hk : K ⊆ R := inter_subset_left
  have hl : L ⊆ K := keep_mono
  refine (chargeAt_subadditive v.unit (q.planar.locality hd)
    (q.planar.isotone hl) (q.planar.isotone hk)).trans (add_le_add ?_ ?_)
  · have ho' : IsOpen K := keep_open ho roof_open
    have hn' : 0 ∉ K := fun h => hn (hk h)
    obtain ⟨u,hx,hu⟩ := exchange hg
    rw [← chargeAt_fixed u v.unit (hx T),hu L (keep_open ho roof_open) (fun h => hn' (hl h)),
      hu K ho' hn',hu Y hy hyn]
    have hd' : Disjoint (J '' K) (J '' Y) := by
      rw [J_image,J_image]
      exact (hd.mono_left hk).preimage _
    exact first_tip p q v hr hc (J_open ho' hn') hd' ((keep_near p.size hn).trans hi)
      hf' hp (keep_far hn) (image_mono hl)
  exact first_tip p q v hr hc ho hd he hf hp (fun _ h => ⟨h.1,.inr h.2⟩) hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit
end
