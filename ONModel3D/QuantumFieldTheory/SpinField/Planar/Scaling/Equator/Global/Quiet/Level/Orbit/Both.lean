module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Panel
import UniqueCFT.Entropy.Pulse.Transport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Read the two sides of the equator on the same lower-half-plane
comparison. On the reverse side the observation is reflected together
with the excision in both conditioning algebras. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit

open Set Metric Loop.Time
open Strong.Hinge (Paid)
open Strong.Opening (frameCharge)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Pulse (above open_above)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {T : ℝ} {τ : ℕ → ℝ} {V : Filter Light.Index}
    {R L Y : Set ℂ} {l s C b : ℝ}

local notation "𝓜" => planeNet G.net

theorem Test.conjugate (p : Test l s Y) : Test l s (conj '' Y) := by
  refine ⟨p.scale,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [Complex.conj_re]
    exact p.length x hx
  rintro _ ⟨x,hx,rfl⟩
  rw [Complex.conj_im,abs_neg]
  exact p.height x hx

theorem reflected_lower (Y : Set ℂ) (l : ℝ) :
    conj '' (Y ∩ ball 0 l) = (conj '' Y) ∩ ball 0 l := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z,⟨hz,hi⟩,rfl⟩
    exact ⟨mem_image_of_mem _ hz,mem_ball_zero_iff.mpr ((Complex.norm_conj z).trans_lt
      (mem_ball_zero_iff.mp hi))⟩
  rintro _ ⟨⟨z,hz,rfl⟩,hi⟩
  exact ⟨z,⟨hz,mem_ball_zero_iff.mpr ((Complex.norm_conj z).symm.trans_lt
    (mem_ball_zero_iff.mp hi))⟩,rfl⟩

theorem reflected_upper (Y : Set ℂ) :
    bottom \ closure (conj '' Y) ⊆ conj '' (above 0 \ closure Y) := by
  intro z hz
  refine ⟨conj z,⟨?_,?_⟩,starRingEnd_self_apply _⟩
  · change 0 < (conj z).im
    rw [Complex.conj_im,neg_pos]
    exact hz.1
  intro hh
  have hi := mem_closure_image Complex.continuous_conj.continuousAt hh
  rw [starRingEnd_self_apply] at hi
  exact hz.2 hi

variable [TopologicalSpace.SeparableSpace H]
    (q : Lower.Source G τ V) (v : Vacuum (ξ T)) (hr : Corner.Rotations G ξ)
    (hg : Disk.Great G ξ) (ha : Disk.Rotation.Axial G ξ)
    (hc : ∀ M, IsOpen M → Set.Nonempty M → Cyclic ((planeNet G.net) M) G.vacuum)
    (hC : 0 ≤ C) (hu : Pivot.Uniform (ξ T) (planeNet G.net) C)
    (hf : RingCost (ξ T) (planeNet G.net) l s C)
    (hb : 0 ≤ b) (hp : Paid (ξ T) (planeNet G.net) (ratio*l) (thickness (16*s)) 0 b)

include q v hr hg ha hc hC hu hf hb hp

theorem Test.bound (p : Test l s Y) (ho : IsOpen R) (hy : IsOpen Y) (hd : Disjoint R Y)
    (hR : R ⊆ bottom) (hh : bottom \ closure Y ⊆ R) :
    chargeAt (ξ T) (𝓜 (R ∩ ball 0 l)) (𝓜 R) (𝓜 Y) ≤
      ENNReal.ofReal (2*price l s C + 3*b) := by
  let j := swap (left l)
  have hn : (pole (left l):ℂ) ∉ R := fun h => pole_out _ (hR h)
  have h₁ : j '' R ⊆ bottom := image_subset_iff.mpr fun z hz => (swap_bottom _ _).mpr (hR hz)
  have h₂ := Set.disjoint_image_of_injective (swap_inj (left l)) hd
  have hi : (j '' R) ∩ core l ⊆ j '' (R ∩ ball 0 l) := by
    rintro _ ⟨⟨z,hz,rfl⟩,ht⟩
    refine ⟨z,⟨hz,?_⟩,rfl⟩
    have h := swap_inside p.scale.length (mem_image_of_mem _ ht)
    rwa [swap_twice] at h
  rw [swap_charge hg v (left l) (ho.inter isOpen_ball) ho hy inter_subset_left hR p.out]
  have hk := q.planar.locality h₂
  refine (chargeAt_le_of_interval v.unit (q.planar.isotone hi) le_rfl
    (hk.mono (q.planar.isotone (image_mono inter_subset_left)) le_rfl) hk).trans ?_
  exact side q v hr hg ha hc hC hu hf hp p.first p.next (swap_open _ ho hn)
    (swap_open _ hy p.out) h₂ h₁ (swap_full _ hh) hb

theorem both (p : Scale l s) (hl : Disk.Rotation.Line G ξ) :
    Paid (ξ T) 𝓜 l (thickness s) 0 ((4*10^70*C)*cost l s + 6*b) := by
  have m : Seamless 𝓜 := ⟨q.planar,q.circles⟩
  let Y := panel l s
  have hy : IsOpen Y := panel_open _ _
  have ht := q.planar.spatial_test (q.circles 1 one_pos) hc hy
    (isBounded_ball.subset p.panel_small)
  have hi : Y ⊆ above 0 := fun _ h => h.2.1
  have h₁ := p.panel_test.bound q v hr hg ha hc hC hu hf hb hp bottom_open hy
    (opposite_disjoint.mono_right hi) Subset.rfl sdiff_subset
  let R := above 0 \ closure Y
  have ho : IsOpen R := (open_above 0).sdiff isClosed_closure
  have h₂ : chargeAt (ξ T) (𝓜 (R ∩ ball 0 l)) (𝓜 R) (𝓜 Y) ≤
      ENNReal.ofReal (2*price l s C + 3*b) := by
    obtain ⟨u,_,hx,he⟩ := hl
    rw [← chargeAt_fixed u v.unit (hx T),he _ (ho.inter isOpen_ball),he _ ho,he _ hy,
      reflected_lower]
    refine p.panel_test.conjugate.bound q v hr hg ha hc hC hu hf hb hp
      (Complex.conjLIE.toHomeomorph.isOpenMap _ ho)
      (Complex.conjLIE.toHomeomorph.isOpenMap _ hy)
      (Set.disjoint_image_of_injective (starRingEnd ℂ).injective ?_) ?_ (reflected_upper _)
    · exact disjoint_left.mpr fun _ hz hy => hz.2 (subset_closure hy)
    rintro _ ⟨z,hz,rfl⟩
    change (conj z).im < 0
    rw [Complex.conj_im,neg_lt_zero]
    exact hz.1
  refine centered m hr hl v p ((split q v ht isOpen_ball (Refined.Cell.disk m 0 p.length.1)
    hy (panel_rim m hr _ _) p.panel_small hi).trans ((add_le_add h₁ h₂).trans ?_))
  have hh := p.price_nonneg hC
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold price
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit
end
