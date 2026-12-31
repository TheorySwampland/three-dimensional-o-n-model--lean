module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Approx
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Display
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Split
import Mathlib.Tactic.Linarith
import UniqueCFT.Conformal.WordVacuum

/-! A graph obtained by raising a patch of a reference circle is
priced in the outer frame by one display. Include the raised patch
in the measurement after changing the condition back to that circle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Set Biarc
open Strong.Opening (frameCharge union_net)
open Strong.Hinge (arc arc_open Paid)
open Refined.Cell (Seam rim_inter)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {D B J Y : Set ℂ}
    {f : Frame} {a l w u : ℝ}

local notation "𝓜" => planeNet G.net

theorem raised (m : Seamless 𝓜) (v : Vacuum x) (he : Approximable (𝓜 J).commutant)
    (hd : IsOpen D) (hb : IsOpen B) (hj : IsOpen J) (hy : IsOpen Y)
    (hs : Seam 𝓜 (frontier B)) (hr : Seam 𝓜 (frontier J)) (hm : Bornology.IsBounded J)
    (hi : B ∩ J ⊆ D) (hk : Y ⊆ J) (hn : Disjoint D Y) :
    frameCharge x 𝓜 D J Y ≤ frameCharge x 𝓜 B J (((D ∩ J) ∪ Y) \ closure (B ∩ J)) := by
  have hJ : (D ∩ J) ∪ Y ⊆ J := union_subset inter_subset_right hk
  have ha : Apart (𝓜 ((D ∩ J) ∪ Y)) (𝓜 J).commutant := by
    rw [Apart,VonNeumannAlgebra.commutant_commutant]
    exact m.planar.isotone hJ
  have hu := (hd.inter hj).union hy
  have hh : Tip.Covers (𝓜 (D ∩ J)) (join (𝓜 (D ∩ J)) (𝓜 J).commutant)
      (𝓜 Y) (𝓜 (B ∩ J)) (𝓜 ((D ∩ J) ∪ Y)) (𝓜 J).commutant :=
    ⟨he,ha,𝓜 (D ∩ J),m.planar.isotone (subset_inter hi inter_subset_right),le_rfl,
      le_rfl,(union_net m (hd.inter hj) hy).symm.le⟩
  refine (hh.bound v (m.planar.locality (hn.mono_left inter_subset_left))).trans ?_
  have hp := frame_control m v (hb.inter hj) hu hj
    ((subset_inter hi inter_subset_right).trans (show D ∩ J ⊆ (D ∩ J) ∪ Y from subset_union_left))
    (rim_inter m hs hr) hr ha le_rfl hm (sdiff_subset.trans hJ)
  rw [frameCharge,inter_assoc,inter_self] at hp
  exact hp

theorem price_raised (m : Seamless 𝓜) (v : Vacuum x) (he : Approximable (𝓜 J).commutant)
    (hd : IsOpen D) (hj : IsOpen J) (hy : IsOpen Y)
    (hs : Seam 𝓜 (frontier (arc f a))) (hr : Seam 𝓜 (frontier J))
    (hm : Bornology.IsBounded J) (hi : arc f a ∩ J ⊆ D) (hk : Y ⊆ J) (hn : Disjoint D Y)
    (hf : -(3/4:ℝ) ≤ f.base 0) (hl : f.disk l ⊆ J)
    (hw : ∀ z ∈ (D ∩ J) ∪ Y, z ∉ arc f a →
      z ∈ f.disk (l/1000000) ∧ -w ≤ f.score a (stereo z))
    (hp : Paid x 𝓜 l w a u) : frameCharge x 𝓜 D J Y ≤ ENNReal.ofReal u := by
  refine (raised m v he hd (arc_open _ _) hj hy hs hr hm hi hk hn).trans (hp f J _ ?_)
  have hh (z : ℂ) (hz : z ∈ ((D ∩ J) ∪ Y) \ closure (arc f a ∩ J)) : z ∉ arc f a :=
    fun h => hz.2 (subset_closure ⟨h,union_subset inter_subset_right hk hz.1⟩)
  exact ⟨hf,hj,hl,((hd.inter hj).union hy).sdiff isClosed_closure,
    fun z hz => (hw z hz.1 (hh z hz)).1,fun z hz =>
      ⟨(hw z hz.1 (hh z hz)).2,le_of_not_gt (hh z hz)⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end

/-! Combine two pivot pairs, one along each side, with the large
frame estimate on the reference circle. The two pairs can use
independent charts and observation widths. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Set Metric Biarc Loop.Time
open Strong.Opening (frameCharge)
open Strong.Hinge (arc Paid)
open Refined.Cell (Seam)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {T : ℝ} {τ : ℕ → ℝ} {V : Filter Light.Index}
    {D B Y : Set Space} {F J K : Set ℂ} {C l a w u : ℝ} {R S : ℝ≥0∞}

local notation "𝓜" => planeNet G.net

def Expansion (x : H) (M : Set ℂ → VonNeumannAlgebra H) (C : ℝ)
    (D Y : Set Space) (F J : Set ℂ) (R : ℝ≥0∞) : Prop :=
  ∃ f k a b l s g α β d e u w, Relay f k a b s ∧
    (∀ r ∈ Icc a (2*a), Pilot x M f D Y r l s g α d u) ∧
    (∀ r ∈ Icc b (2*b), Pilot x M k D Y r l s g β e w) ∧
    f.disk a ⊆ F ∧ J ⊆ k.disk b ∧ fare l g d u C + fare l g e w C ≤ R

theorem unmask {A Y : Set ℂ} (ha : IsOpen A) (hd : Disjoint A Y) (F : Set ℂ) :
    (A ∩ F) \ closure Y = A ∩ F := by
  have hi : Y ⊆ Aᶜ := fun _ hy hx => disjoint_left.mp hd hx hy
  exact Subset.antisymm sdiff_subset fun _ hz => ⟨hz,fun he => closure_minimal hi ha.isClosed_compl he hz.1⟩

variable [TopologicalSpace.SeparableSpace H]

theorem Expansion.price (p : Expansion (ξ T) 𝓜 C D Y F J R)
    (q : Lower.Source G τ V) (v : Vacuum (ξ T))
    (hr : Corner.Rotations G ξ) (hl : Disk.Rotation.Line G ξ)
    (hc : ∀ U, IsOpen U → Set.Nonempty U → Cyclic (𝓜 U) G.vacuum)
    (hC : 0 ≤ C) (hu : Uniform (ξ T) 𝓜 C)
    (hd : IsOpen D) (hy : IsOpen Y) :
    chargeAt (ξ T) (𝓜 (((stereo ⁻¹' D) ∩ F) \ closure (stereo ⁻¹' Y)))
      (𝓜 (((stereo ⁻¹' D) ∩ J) \ closure (stereo ⁻¹' Y))) (𝓜 (stereo ⁻¹' Y)) ≤ R := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,h,p,p',hi,hj,hR⟩ := p
  exact (h.price p p' q v hr hl hc hC hu hd hy hi hj).trans hR

theorem enlarge (q : Lower.Source G τ V) (v : Vacuum (ξ T))
    (hr : Corner.Rotations G ξ) (hl : Disk.Rotation.Line G ξ)
    (hc : ∀ U, IsOpen U → Set.Nonempty U → Cyclic (𝓜 U) G.vacuum)
    (hC : 0 ≤ C) (hu : Uniform (ξ T) 𝓜 C)
    (hd : IsOpen D) (hb : IsOpen B) (hy : IsOpen Y)
    (hf : IsOpen F) (hj : IsOpen J) (hk : IsOpen K)
    (hs : Seam 𝓜 (frontier F)) (hs' : Seam 𝓜 (frontier J))
    (hs'' : Seam 𝓜 (frontier (stereo ⁻¹' Y)))
    (h₁ : stereo ⁻¹' Y ⊆ F) (h₂ : F ⊆ J) (h₃ : J ⊆ K)
    (h₄ : Disjoint (stereo ⁻¹' D) (stereo ⁻¹' Y))
    (h₅ : Disjoint (stereo ⁻¹' D) (stereo ⁻¹' B))
    (h₆ : Bornology.IsBounded J) (h₇ : ((stereo ⁻¹' B) ∩ K).Nonempty)
    (h₈ : Push (stereo ⁻¹' D) J ((stereo ⁻¹' B) ∩ K))
    (p : Expansion (ξ T) 𝓜 C D Y F J R) (p' : Expansion (ξ T) 𝓜 C B Y F K S)
    {f : Frame} (he : Approximable (𝓜 J).commutant)
    (hi : arc f a ∩ J ⊆ stereo ⁻¹' D) (ha : -(3/4:ℝ) ≤ f.base 0) (hL : f.disk l ⊆ J)
    (hw : ∀ z ∈ ((stereo ⁻¹' D) ∩ J) ∪ (stereo ⁻¹' Y), z ∉ arc f a →
      z ∈ f.disk (l/1000000) ∧ -w ≤ f.score a (stereo z))
    (hp : Paid (ξ T) 𝓜 l w a u) :
    frameCharge (ξ T) 𝓜 (stereo ⁻¹' D) F (stereo ⁻¹' Y) ≤ R + ENNReal.ofReal u + S := by
  have m : Seamless 𝓜 := ⟨q.planar,q.circles⟩
  have hD := hd.preimage stereo_continuous
  have hY := hy.preimage stereo_continuous
  have ht := q.planar.spatial_test (q.circles 1 one_pos) hc hY (h₆.subset (h₁.trans h₂))
  have h := p.price q v hr hl hc hC hu hd hy
  rw [unmask hD h₄ F,unmask hD h₄ J] at h
  refine (two_frames q v (UniqueCFT.Entropy.PulseWord.Algebra.vacuum q.unit) ht
    hD (hb.preimage stereo_continuous) hf hj hk hY hs hs' hs'' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈).trans
    (add_le_add (add_le_add h ?_) (p'.price q v hr hl hc hC hu hb hy))
  exact price_raised m v he hD hj hY (f.score_rim m hr _ _) hs' h₆ hi (h₁.trans h₂)
    h₄ ha hL hw hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end
