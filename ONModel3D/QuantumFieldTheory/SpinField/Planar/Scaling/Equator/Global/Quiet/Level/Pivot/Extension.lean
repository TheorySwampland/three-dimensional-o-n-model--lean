module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Relay
import Mathlib.Tactic.Linarith

/-! One pivot can carry an arbitrary enlargement, provided both
regions coincide with the same ball throughout its forward corridor.
The deleted observation is kept fixed during the turn. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Real Metric Set Biarc Loop.Time
open Strong.Hinge (arc Paid)
open Refined.Cell (Seam)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {f : Frame} {D L R Y : Set Space} {r l s g a d b C : ℝ}

def masked (D L Y : Set Space) := (D ∩ L) ∩ shielded Y

theorem masked_mono (hi : L ⊆ R) : masked D L Y ⊆ masked D R Y :=
  fun _ hz => ⟨⟨hz.1.1,hi hz.1.2⟩,hz.2⟩

theorem masked_open (hd : IsOpen D) (hl : IsOpen L) (Y : Set Space) :
    IsOpen (masked D L Y) := (hd.inter hl).inter (guard_open _)

theorem masked_disjoint (D L Y : Set Space) : Disjoint (stereo ⁻¹' masked D L Y) (stereo ⁻¹' Y) :=
  disjoint_left.mpr fun _ hz hy => hz.2 (subset_closure (mem_image_of_mem stereo hy))


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {T : ℝ} {τ : ℕ → ℝ} {V : Filter Light.Index}

local notation "𝓜" => planeNet G.net

structure Pilot (x : H) (M : Set ℂ → VonNeumannAlgebra H)
    (f : Frame) (D Y : Set Space) (r l s g a d b : ℝ) : Prop where
  base : -(3/4:ℝ) ≤ f.base 0
  observe : Local f Y
  path : Path (chart f ⁻¹' D) (corridor r s) r l s
  shallow : Shallow (chart f ⁻¹' D) r
  rim : Seam M (frontier (chart f ⁻¹' D))
  sweep : Seam M (frontier (sector (chart f ⁻¹' D) r l))
  band : Band (chart f ⁻¹' D) (chart f ⁻¹' Y) r d
  short_time : l ∈ short
  width : 0 < d
  angle : d ≤ l/4
  bend : |a| ≤ 11
  core : 0 < g
  small : 10000000*g ≤ s
  near : (chart f ⁻¹' D) ∩ ball 0 (2*s) = arc (axis 0) a ∩ ball 0 (2*s)
  away : Disjoint (chart f ⁻¹' Y) (ball 0 (2*s))
  paid : Paid x M (s/2) (4*g) (-a) b

def fare (l g d b C : ℝ) :=
  ENNReal.ofReal (4*d/l) * ENNReal.ofReal ((10^15 * log (exp 1/g))*C) + ENNReal.ofReal b

theorem Pilot.price [TopologicalSpace.SeparableSpace H]
    (p : Pilot (ξ T) 𝓜 f D Y r l s g a d b)
    (q : Lower.Source G τ V) (v : Vacuum (ξ T))
    (hr : Corner.Rotations G ξ) (hl : Disk.Rotation.Line G ξ)
    (hc : ∀ U, IsOpen U → Set.Nonempty U → Cyclic (𝓜 U) G.vacuum)
    (hC : 0 ≤ C) (hu : Uniform (ξ T) 𝓜 C)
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
  refine chart_price q v hr hl hc hC hu p.base (masked_open hd ho _)
    (masked_open hd ho' _) hy (masked_mono he) hn (hR.mono (fun _ hz => hz.1.2))
    p.observe p.path p.shallow (hd.preimage (chart_continuous f)) p.rim p.sweep
    p.band p.short_time p.width p.angle ?_ ?_ ?_ p.bend p.core p.small ?_ p.away p.paid
  · exact fun _ hz => ⟨⟨hz.1.1.1,hi ⟨hz.1.1.2,hz.2⟩⟩,hz.1.2⟩
  · exact fun _ hz => ⟨hz.1.1.1,hj ⟨hz.1.1.2,hz.2⟩⟩
  · intro z hz
    refine ⟨⟨hz.1.1.1,hk hz.1.1.2⟩,?_⟩
    change z ∈ chart f ⁻¹' shielded Y
    rw [hh]
    exact hz.2
  rw [← p.near]
  refine Subset.antisymm (fun _ hz => ⟨hz.1.1.1,hz.2⟩) ?_
  intro z hz
  refine ⟨⟨⟨hz.1,hk (ball_subset_ball hs hz.2)⟩,?_⟩,hz.2⟩
  change z ∈ chart f ⁻¹' shielded Y
  rw [hh]
  intro hx
  obtain ⟨w,hw,hy'⟩ := _root_.mem_closure_iff.mp hx _ isOpen_ball hz.2
  exact disjoint_left.mp p.away hy' hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end

/-! Both turns of an enlargement, including the case where the
initial and final frames are off center. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Real Metric Set Biarc Loop.Time
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {f k : Frame} {D Y : Set Space} {F J : Set ℂ} {a b l s g α β d e u w C : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {T : ℝ} {τ : ℕ → ℝ} {V : Filter Light.Index}

local notation "𝓜" => planeNet G.net

theorem Relay.price [TopologicalSpace.SeparableSpace H]
    (h : Relay f k a b s)
    (p : ∀ r ∈ Icc a (2*a), Pilot (ξ T) 𝓜 f D Y r l s g α d u)
    (p' : ∀ r ∈ Icc b (2*b), Pilot (ξ T) 𝓜 k D Y r l s g β e w)
    (q : Lower.Source G τ V) (v : Vacuum (ξ T))
    (hr : Corner.Rotations G ξ) (hl : Disk.Rotation.Line G ξ)
    (hc : ∀ U, IsOpen U → Set.Nonempty U → Cyclic (𝓜 U) G.vacuum)
    (hC : 0 ≤ C) (hu : Uniform (ξ T) 𝓜 C)
    (hd : IsOpen D) (hy : IsOpen Y)
    (hi : f.disk a ⊆ F) (hj : J ⊆ k.disk b) :
    chargeAt (ξ T) (𝓜 (((stereo ⁻¹' D) ∩ F) \ closure (stereo ⁻¹' Y)))
      (𝓜 (((stereo ⁻¹' D) ∩ J) \ closure (stereo ⁻¹' Y))) (𝓜 (stereo ⁻¹' Y)) ≤
      fare l g d u C + fare l g e w C := by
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
  have h₁ := p.price (L := ball f.base a) (R := link f k a b) q v hr hl hc hC hu hd hy isOpen_ball (link_open f k a b)
    subset_union_left h.local_link (fun _ hz => h.first p.path.size.2 hz.2 hz.1)
    (fun z hz => by rw [← he]; exact h.first p.path.size.2 hz.2 hz.1)
    (by rw [← he]; exact preimage_mono subset_union_left)
    (by linarith only [hr'.1,h.room,h.chip])
  have h₂ := p'.price (L := link f k a b) (R := ball k.base b) q v hr hl hc hC hu hd hy (link_open f k a b) isOpen_ball
    h.connected hl' (fun _ hz => h.second p'.path.size.2 hz.2 hz.1)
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end
