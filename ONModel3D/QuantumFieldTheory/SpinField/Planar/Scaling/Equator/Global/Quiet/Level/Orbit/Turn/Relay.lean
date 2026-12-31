module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Turn.Pilot
import Mathlib.Tactic.Linarith

/-! Two straight pivots with a common charge allowance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit.Turn

open Real Metric Set Biarc Loop.Time Pivot
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {f k : Frame} {D Y : Set Space} {F J : Set ℂ} {a b l s g d u C : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {T : ℝ} {τ : ℕ → ℝ} {V : Filter Light.Index}

local notation "𝓜" => planeNet G.net

theorem relay [TopologicalSpace.SeparableSpace H]
    (h : Relay f k a b s)
    (p : ∀ r ∈ Icc a (2*a), Turn.Pilot (ξ T) 𝓜 f D Y r l s g d u C)
    (p' : ∀ r ∈ Icc b (2*b), Turn.Pilot (ξ T) 𝓜 k D Y r l s g d u C)
    (q : Lower.Source G τ V) (v : Vacuum (ξ T))
    (hr : Corner.Rotations G ξ) (hl : Disk.Rotation.Line G ξ)
    (hc : ∀ U, IsOpen U → Set.Nonempty U → Cyclic (𝓜 U) G.vacuum)
    (hd : IsOpen D) (hy : IsOpen Y)
    (hi : f.disk a ⊆ F) (hj : J ⊆ k.disk b) :
    chargeAt (ξ T) (𝓜 (((stereo ⁻¹' D) ∩ F) \ closure (stereo ⁻¹' Y)))
      (𝓜 (((stereo ⁻¹' D) ∩ J) \ closure (stereo ⁻¹' Y))) (𝓜 (stereo ⁻¹' Y)) ≤
      fare l g d u C + fare l g d u C := by
  obtain ⟨r,hr',he⟩ := chart_ball f (r := a)
    ⟨h.small,by linarith only [h.outer,h.size]⟩
  obtain ⟨t,ht,he'⟩ := chart_ball k (r := b)
    ⟨by linarith only [h.outer,h.small],by linarith only [h.size]⟩
  specialize p r hr'
  specialize p' t ht
  have hl' : Local k (ball k.base b) := by
    intro y hy'
    rw [← dist_eq_norm]
    linarith only [mem_ball.mp hy',h.size]
  have h₁ := p.price (L := ball f.base a) (R := link f k a b) q v hr hl hc hd hy isOpen_ball (link_open f k a b)
    subset_union_left h.local_link (fun _ hz => h.first p.size.2 hz.2 hz.1)
    (fun z hz => by rw [← he]; exact h.first p.size.2 hz.2 hz.1)
    (by rw [← he]; exact preimage_mono subset_union_left)
    (by linarith only [hr'.1,h.room,h.chip])
  have h₂ := p'.price (L := link f k a b) (R := ball k.base b) q v hr hl hc hd hy (link_open f k a b) isOpen_ball
    h.connected hl' (fun _ hz => h.second p'.size.2 hz.2 hz.1)
    (by rw [he']; exact inter_subset_left) he'.symm.subset
    (by linarith only [ht.1,h.outer,h.room,h.chip])
  have h₃ := q.planar.locality (masked_disjoint D (ball k.base b) Y)
  have h₄ := p.observe.guard_stereo p.base
  refine le_trans ?_ ((chargeAt_subadditive v.unit h₃
    (q.planar.isotone (preimage_mono (masked_mono subset_union_left)))
    (q.planar.isotone (preimage_mono (masked_mono h.connected)))).trans (add_le_add h₁ h₂))
  refine chargeAt_le_of_interval v.unit (q.planar.isotone ?_) (q.planar.isotone ?_)
    (q.planar.locality (disjoint_left.mpr fun _ hz hy' => hz.2 (subset_closure hy'))) h₃
  · intro z hz
    have hh : z ∈ stereo ⁻¹' shielded Y := hz.2
    rw [h₄] at hh
    exact ⟨⟨hz.1.1,hi (by change ‖stereo z-f.base‖ < a; rw [← dist_eq_norm]; exact hz.1.2)⟩,hh⟩
  intro z hz
  refine ⟨⟨hz.1.1,mem_ball.mpr ?_⟩,?_⟩
  · rw [dist_eq_norm]
    exact hj hz.1.2
  change z ∈ stereo ⁻¹' shielded Y
  rw [h₄]
  exact hz.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit.Turn
end
