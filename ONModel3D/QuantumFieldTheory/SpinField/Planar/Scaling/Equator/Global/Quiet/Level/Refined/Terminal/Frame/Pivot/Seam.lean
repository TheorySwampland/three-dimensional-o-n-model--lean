module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Frame.Pivot.Side

/-! The common test and the two strict sides partition the frame off six circles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Collar

open Set Metric Biarc Pivot
open Pivot.Join (patch Data)
open scoped RealInnerProductSpace

variable {f k : Frame} {a b h L r : ℝ} {y : Space} {z : ℂ} {e : Bool} {p : Patch} {s : Support}

def edge (p : Patch) (f : Frame) (b r : ℝ) :=
  Tent.rim p ∪ (Tent.edge (clip true f b r) ∪ Tent.edge (clip false f b r))

theorem pole (h : s.Upright) : s.pole ≠ 0 := by
  intro he
  have hi := h.normal
  rw [he] at hi
  change (1:ℝ)/2 ≤ 0 at hi
  norm_num at hi

theorem dichotomy (he : z ∉ Tent.rim p) (e : Bool) :
    stereo z ∈ side e p ∨ stereo z ∈ side (!e) p := by
  have hi := or_iff_not_imp_left.mpr (Tent.missing he)
  cases e
  · exact hi.symm
  exact hi

theorem cut_cases (he : z ∉ Tent.edge s) (e : Bool) :
    stereo z ∈ half e s ∨ stereo z ∈ half (!e) s := by
  have hi := or_iff_not_imp_left.mpr (Tent.no_edge he)
  cases e
  · exact hi.symm
  exact hi

theorem paired (he : z ∉ edge p f b r) (e : Bool) :
    stereo z ∈ core e p (clip e f b r) ∨ stereo z ∈ free e p (clip e f b r) := by
  have hn : z ∉ Tent.edge (clip e f b r) := by
    cases e
    · exact fun h => he (.inr (.inr h))
    exact fun h => he (.inr (.inl h))
  rcases dichotomy (fun h => he (.inl h)) e with hs|hs
  · rcases cut_cases hn e with hi|hi
    · exact .inl ⟨hs,hi⟩
    exact .inr (.inr hi)
  exact .inr (.inl hs)

theorem partition (he : z ∉ edge p f b r) (e : Bool) :
    stereo z ∈ core e p (clip e f b r) ∨ stereo z ∈ core (!e) p (clip (!e) f b r) ∨
      stereo z ∈ slit p f b r := by
  rcases paired he e with hi|hi
  · exact .inl hi
  exact .inr ((paired he (!e)).imp_right fun hj => (mem_slit (e := e)).mpr ⟨hi,hj⟩)

theorem included (e : Bool) (p : Patch) (s : Support) : side e p ⊆ free (!e) p s := by
  unfold free
  rw [Bool.not_not]
  exact subset_union_left

theorem half_apart (e : Bool) (s : Support) : Disjoint (half e s) (half (!e) s) := by
  cases e
  · exact s.disjoint.symm
  exact s.disjoint

theorem off_closure {Z J : Set ℂ} (ho : IsOpen Z) (hd : Disjoint Z J) :
    Disjoint Z (closure J) := by
  exact disjoint_left.mpr fun _ hz hj =>
    closure_minimal (show J ⊆ Zᶜ from fun _ hy hx => disjoint_left.mp hd hx hy)
      ho.isClosed_compl hj hz

open Refined.Cell (Seam rim_inter rim_union)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {T C t u v : ℝ} {F N U : Set ℂ}

local notation "𝓜" => planeNet G.net

theorem edge_seam (m : Seamless 𝓜) (hr : Corner.Rotations G ξ) (hp : p.Upright)
    (hc : ∀ e, (clip e f b r).Upright) : Seam 𝓜 (edge p f b r) := by
  have hi {s : Support} (hs : s.Upright) : Seam 𝓜 (Tent.edge s) :=
    spherical m hr (pole hs) _
  exact (((hi hp.floor).union (hi hp.roof)).union ((hi hp.left).union
    (hi hp.right))).union ((hi (hc true)).union (hi (hc false)))

theorem half_seam (m : Seamless 𝓜) (hr : Corner.Rotations G ξ) (hs : s.Upright)
    (e : Bool) : Seam 𝓜 (frontier (stereo ⁻¹' half e s)) := by
  cases e
  · exact s.reverse.seam m hr (neg_ne_zero.mpr (pole hs))
  exact s.seam m hr (pole hs)

theorem side_seam (m : Seamless 𝓜) (hr : Corner.Rotations G ξ) (hp : p.Upright)
    (e : Bool) : Seam 𝓜 (frontier (stereo ⁻¹' side e p)) := by
  cases e
  · exact rim_inter m (half_seam m hr hp.floor false)
      (rim_union m (half_seam m hr hp.roof false) (rim_union m
        (half_seam m hr hp.left false) (half_seam m hr hp.right false)))
  exact rim_union m (half_seam m hr hp.floor true)
    (rim_inter m (half_seam m hr hp.roof true) (rim_inter m
      (half_seam m hr hp.left true) (half_seam m hr hp.right true)))

theorem slit_seam (m : Seamless 𝓜) (hr : Corner.Rotations G ξ) (hp : p.Upright)
    (hc : ∀ e, (clip e f b r).Upright) : Seam 𝓜 (frontier (stereo ⁻¹' slit p f b r)) := by
  have hi (e : Bool) : Seam 𝓜 (frontier (stereo ⁻¹' free e p (clip e f b r))) :=
    rim_union m (side_seam m hr hp (!e)) (half_seam m hr (hc e) (!e))
  exact rim_inter m (hi true) (hi false)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Collar
end
