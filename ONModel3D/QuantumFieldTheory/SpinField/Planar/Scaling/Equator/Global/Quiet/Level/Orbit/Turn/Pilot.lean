module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Turn.Track
import Mathlib.Tactic.Linarith

/-! An enlargement through a chart with a prepaid sweep. This
allows a straight side at the pivot and at the outer end. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit.Turn

open Real Metric Set Biarc Loop.Time Pivot
open Strong.Hinge (arc Paid)
open Refined.Cell (Seam)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {f : Frame} {D L R Y : Set Space} {r l s g a d b C : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {T : ℝ} {τ : ℕ → ℝ} {V : Filter Light.Index}

local notation "𝓜" => planeNet G.net

structure Pilot (x : H) (M : Set ℂ → VonNeumannAlgebra H)
    (f : Frame) (D Y : Set Space) (r l s g d b C : ℝ) : Prop where
  base : -(3/4:ℝ) ≤ f.base 0
  observe : Local f Y
  size : r ∈ Ioc (0:ℝ) (1/1000)
  width : s ∈ Ioc 0 r
  short_time : l ∈ Icc (0:ℝ) (1/10^16)
  opening : 0 < d
  angle : d ≤ l/4
  core : 0 < g
  small : 10000000*g ≤ s
  near : (chart f ⁻¹' D) ∩ ball 0 (2*s) = arc (axis 0) 0 ∩ ball 0 (2*s)
  away : Disjoint (chart f ⁻¹' Y) (ball 0 (2*s))
  paid : Paid x M (s/2) (4*g) 0 b
  model : ∃ A : Set ℂ, A ∩ ball 0 r = (chart f ⁻¹' D) ∩ ball 0 r ∧ IsOpen A ∧
    Thin A r ∧ Shallow A r ∧ Seam M (frontier (sector A r l)) ∧
    Band A (chart f ⁻¹' Y) r d ∧ sweepCost x M A (corridor r s) (cone s g) r l ≤
    ENNReal.ofReal ((10^15 * log (exp 1/g))*C)

theorem Pilot.price [TopologicalSpace.SeparableSpace H]
    (p : Turn.Pilot (ξ T) 𝓜 f D Y r l s g d b C)
    (q : Lower.Source G τ V) (v : Vacuum (ξ T))
    (hr : Corner.Rotations G ξ) (hl : Disk.Rotation.Line G ξ)
    (hc : ∀ U, IsOpen U → Set.Nonempty U → Cyclic (𝓜 U) G.vacuum)
    (hd : IsOpen D) (hy : IsOpen Y) (ho : IsOpen L) (ho' : IsOpen R)
    (he : L ⊆ R) (hR : Local f R)
    (hi : (chart f ⁻¹' R) ∩ forwardZone r s ⊆ chart f ⁻¹' L)
    (hj : (chart f ⁻¹' R) ∩ forwardZone r s ⊆ ball 0 r)
    (hk : ball 0 r ⊆ chart f ⁻¹' R) (hs : 2*s ≤ r) :
    chargeAt (ξ T) (𝓜 (stereo ⁻¹' masked D L Y)) (𝓜 (stereo ⁻¹' masked D R Y))
      (𝓜 (stereo ⁻¹' Y)) ≤ fare l g d b C := by
  have hp : -(3/4:ℝ) ≤ (axis 0).base 0 := by change -(3/4:ℝ) ≤ 1; norm_num
  obtain ⟨m⟩ := Frame.change_frame hr hl hp p.base
  have hh := p.observe.guard_chart m
  have hn : Disjoint (chart f ⁻¹' masked D R Y) (chart f ⁻¹' Y) := by
    refine disjoint_left.mpr fun z hz hy' => ?_
    have hz' : z ∈ chart f ⁻¹' shielded Y := hz.2
    rw [hh] at hz'
    exact hz' (subset_closure hy')
  have h₁ := masked_open hd ho Y
  have h₂ := masked_open hd ho' Y
  have h₃ := masked_mono (D := D) (Y := Y) he
  have h₄ : Local f (masked D R Y) := hR.mono (fun _ hz => hz.1.2)
  rw [charge_chart hr hl v p.base h₁ h₂ hy h₃ h₄ p.observe]
  obtain ⟨A,hA,ha,hthin,hsh,hsw,hband,hcost⟩ := p.model
  have ht : Track A (corridor r s) (chart f ⁻¹' masked D L Y)
      (chart f ⁻¹' masked D R Y) (chart f ⁻¹' Y) r l d := by
    refine corridor_track hsh ha hband hthin p.width.1
      ⟨p.short_time.1,by linarith only [p.short_time.2]⟩ (by linarith only [p.short_time.2]) p.opening p.angle ?_ ?_ ?_
    · exact fun _ hz => ⟨⟨hz.1.1.1,hi ⟨hz.1.1.2,hz.2⟩⟩,hz.1.2⟩
    · exact fun _ hz => hA.symm.subset ⟨hz.1.1.1,hj ⟨hz.1.1.2,hz.2⟩⟩
    intro z hz
    refine ⟨⟨(hA.subset hz.1.1).1,hk hz.1.1.2⟩,?_⟩
    change z ∈ chart f ⁻¹' shielded Y
    rw [hh]
    exact hz.2
  have mm : Seamless 𝓜 := ⟨q.planar,q.circles⟩
  refine Turn.price ht ⟨p.width.1,p.width.2.trans p.size.2⟩ q v hr hc
    (h₁.preimage (chart_continuous f)) (h₂.preimage (chart_continuous f))
    (hy.preimage (chart_continuous f)) (corridor_open r s) h₄.bounded (preimage_mono h₃)
    hn (corridor_rim mm hr p.size.1 s) hsw hcost (a := 0) (by norm_num)
    p.core p.small ?_ p.away (by rw [neg_zero]; exact p.paid)
  rw [← p.near]
  refine Subset.antisymm (fun _ hz => ⟨hz.1.1.1,hz.2⟩) ?_
  intro z hz
  refine ⟨⟨⟨hz.1,hk (ball_subset_ball hs hz.2)⟩,?_⟩,hz.2⟩
  change z ∈ chart f ⁻¹' shielded Y
  rw [hh]
  intro hx
  obtain ⟨w,hw,hy'⟩ := _root_.mem_closure_iff.mp hx _ isOpen_ball hz.2
  exact disjoint_left.mp p.away hy' hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit.Turn
end
