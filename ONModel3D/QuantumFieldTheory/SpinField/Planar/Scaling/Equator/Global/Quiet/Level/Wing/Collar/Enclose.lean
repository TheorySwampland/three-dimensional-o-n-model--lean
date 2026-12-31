module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Collar.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Center
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Dual.Countable
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Exterior
import Mathlib.Tactic.Linarith

/-! Choose a slightly smaller disk with exact exterior duality. The
intermediate gain stays strictly inside it, so enclosing the gain
does not lose any of the radial clearance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing.Collar

open Real Set MeasureTheory Filter Biarc Loop.Time
open Strong.Opening (inset exterior exterior_open)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {G : Ground H} {ξ : ℝ → H} {τ : ℕ → ℝ} {V : Filter Light.Index}
    {X : H} {f : Frame} {p : ℝ × ℝ} {w l b ε t : ℝ} {β : ℝ → ℝ} {U : Set ℂ}

local notation "𝓜" => planeNet G.net

theorem radius_mem (hf : f.base = north) (z : ℂ) (u : ℝ) :
    z ∈ f.disk u ↔ radius z < u := by
  change ‖stereo z - f.base‖ < u ↔ _
  rw [hf]
  rfl

theorem Room.dual (h : Room w l b) (hf : f.base = north) (q : Lower.Source G τ V) :
    ∃ u ∈ Ioo (w-l/16) w, (𝓜 (f.disk u)).commutant = 𝓜 (exterior (f.disk u)) := by
  have hg : -(3/4:ℝ) ≤ f.base 0 := by rw [hf]; change -(3/4:ℝ) ≤ 1; norm_num
  have ht := Refined.Dual.countable_exception q (I := Ioo (w-l/16) w) (D := f.disk)
    (fun _ hr => f.disk_bounded hg (by linarith only [hr.2,h.scale.2]))
    (fun _ _ => f.disk_open _)
    (fun _ hr => Frame.disk_nonempty hf (by linarith only [hr.1,h.scale.1,h.length.2]))
    (fun r _ s _ hrs => (closure_minimal
      (show f.disk r ⊆ {z | radius z ≤ r} from
        fun z hz => ((radius_mem hf z r).mp hz).le)
      (isClosed_le radius_lip.continuous continuous_const)).trans
        (fun z hz => (radius_mem hf z s).mpr (lt_of_le_of_lt hz hrs)))
  by_contra hn
  have hi : (Ioo (w-l/16) w).Countable := by
    apply ht.mono
    intro r hr
    refine ⟨hr,fun he => hn ⟨r,hr,?_⟩⟩
    rw [← he,VonNeumannAlgebra.commutant_commutant]
    rfl
  have hz := hi.measure_zero volume
  rw [Real.volume_Ioo] at hz
  exact (ENNReal.ofReal_pos.mpr (by linarith only [h.length.1] : 0 < w-(w-l/16))).ne' hz

open Journey (old fresh)

theorem Room.localized_gate (h : Room w l b) (g : Journey f p w t)
    (hu : IsOpen U) (hu' : U ⊆ fresh f p w t)
    (hd : ∀ z ∈ U, z ∉ old f p w → radius z ≤ w-l/2)
    {u : ℝ} (hr : u ∈ Ioo (w-l/16) w) :
    Pivot.Gate (inset (shell f p w l) 0) (old f p w ∩ f.disk u)
      (U ∩ f.disk u) (exterior (f.disk u)) (cut w l b) b := by
  have hk (z : ℂ) (hz : z ∈ U) (hn : z ∉ old f p w) :
      cut w l b z < -(120*b) := by
    apply h.low
    unfold offset center
    linarith only [hd z hz hn,h.length.1]
  refine ⟨?_,hu.inter (f.disk_open _),exterior_open _,
    Set.disjoint_left.mpr (fun _ hz hx => hx (subset_closure hz.2)),?_,?_,?_⟩
  · rw [h.inside g.north g.direction]
    rintro z ⟨hz,hp⟩
    change |offset w l z| < l/6 at hz
    have hi := (radius_mem g.north z w).mpr (h.interval hz.le).2
    refine ⟨(g.panel hi).mpr hp,(radius_mem g.north z u).mpr ?_⟩
    unfold offset center at hz
    linarith only [(abs_lt.mp hz).2,hr.1,h.length.1]
  · intro z hz
    have hi : u ≤ radius z := le_of_not_gt fun he =>
      hz (subset_closure ((radius_mem g.north z u).mpr he))
    apply h.high
    unfold offset center
    linarith only [hi,hr.1,h.length.1]
  · intro z hz hx
    refine ⟨?_,hz.2⟩
    by_contra hn
    linarith only [hx,hk z hz.1 hn,h.pos]
  intro z hz hx
  rw [h.inside g.north g.direction]
  refine ⟨lt_trans (h.middle hx) (by linarith only [h.length.1]),(g.panel (hu' hz.1).1).mp ?_⟩
  by_contra hn
  exact (hk z hz.1 hn).not_ge (abs_le.mp hx).1

theorem Room.enclosed_price (h : Room w l b) (g : Journey f p w t)
    (q : Lower.Source G τ V) (v : Vacuum X)
    (hr : Corner.Rotations G ξ) (hc : Corner.Circles G)
    (hε : 0 ≤ ε) (he : Strong.Estimates X 𝓜 48 b ε)
    (k : Bill X 𝓜 l b β) (ha : Regular β (-p.1)) (hc' : Regular β (-p.2))
    (hu : IsOpen U) (hi : old f p w ⊆ U) (hu' : U ⊆ fresh f p w t)
    (hd : ∀ z ∈ U, z ∉ old f p w → radius z ≤ w-l/2) :
    chargeAt X (𝓜 (old f p w)) (𝓜 U) (𝓜 (f.disk w)).commutant ≤
      ENNReal.ofReal (3*ε) + ENNReal.ofReal (β (-p.1)+β (-p.2)) := by
  have m : Seamless 𝓜 := ⟨q.planar,q.circles⟩
  obtain ⟨u,hr',heq⟩ := h.dual g.north q
  have hg : -(3/4:ℝ) ≤ f.base 0 := by rw [g.north]; change -(3/4:ℝ) ≤ 1; norm_num
  have hm := exterior_matrix m hc q.unit (f.disk_open u)
    (f.disk_bounded hg (by linarith only [hr'.2,h.scale.2]))
    (Frame.disk_nonempty g.north (by linarith only [hr'.1,h.length.2,h.scale.1]))
  have hj := h.gate g.north g.direction ⟨g.launch.1,g.launch.2.1⟩ q v hr hc hε he k ha hc'
    (h.localized_gate g hu hu' hd hr')
  rw [← heq] at hj
  refine le_trans (Biarc.enclosed v m g.old_open hu (g.bound.subset hu') (f.disk_open u)
    (g.seams m hr).1 (f.disk_rim m hr _) hm hi (hu'.trans inter_subset_left)
    (fun _ hz => lt_trans hz hr'.2) (Set.Subset.refl _) (Set.Subset.refl _)
    inter_subset_right ?_) hj
  intro z hz
  apply (radius_mem g.north z u).mpr
  linarith only [hd z hz.1 (fun hh => hz.2 (subset_closure hh)),hr'.1,h.length.1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing.Collar
end
