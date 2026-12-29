module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Arc.MeshScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite family of planar neighborhoods handles every moving
column and its distant record at one fixed physical scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Slit

open Set Metric Real
open UniqueCFT.Entropy.Sweep
open Arm.Opening.Guard (spot Flat)

private def cells (T : Finset ℂ) (b : ℝ) : Set ℂ :=
  ⋃ c ∈ T, closedBall c b

private def outside (T : Finset ℂ) (d b : ℝ) : Set ℂ :=
  ball 0 d \ cells T b

private theorem outside_open (T : Finset ℂ) (d b : ℝ) : IsOpen (outside T d b) :=
  isOpen_ball.sdiff (T.finite_toSet.isClosed_biUnion fun _ _ => isClosed_closedBall)

private theorem outside_bound (T : Finset ℂ) (d b : ℝ) :
    Bornology.IsBounded (outside T d b) := isBounded_ball.subset sdiff_subset

private theorem closure_outside_ball {T : Finset ℂ} {d b : ℝ} :
    closure (outside T d b) ⊆ closedBall 0 d :=
  (closure_mono sdiff_subset).trans closure_ball_subset_closedBall

private theorem closure_outside_dist {T : Finset ℂ} {d b : ℝ} {z c : ℂ} (hc : c ∈ T)
    (hz : z ∈ closure (outside T d b)) : b ≤ dist z c := by
  have h : closure (outside T d b) ⊆ {x : ℂ | b ≤ dist x c} :=
    closure_minimal (fun x hx => le_of_not_ge fun hb =>
      hx.2 (mem_iUnion₂.mpr ⟨c,hc,mem_closedBall.mpr hb⟩))
      (isClosed_le continuous_const (continuous_id.dist continuous_const))
  exact h hz

theorem mesh_cover {s d : ℝ} (hs : 0 < s) (hd : 0 < d) :
    ∃ (I : Type) (_ : Fintype I) (K Y Z : I → Set ℂ),
      (∀ i, IsCompact (K i) ∧ IsOpen (Y i) ∧ Bornology.IsBounded (Y i) ∧
        IsOpen (Z i) ∧ Bornology.IsBounded (Z i) ∧
        Disjoint (K i) (closure (Y i)) ∧ closure (Z i) ⊆ Y i) ∧
      ∀ (f : Curve) (t : ℝ) (ω : Circle × ℂ), ω.2 ∈ cell → 1 ≤ exp t*d →
      ∀ w : ℝ, 0 < w → w < 1 → ∀ P Q : Finset Site, Flat P → Flat Q →
        (∀ x ∈ P, spot ω x ∈ Column f w (exp t*d)) →
        (∀ y ∈ Q, ‖y‖ ≤ 8*(exp t*d)) →
        (∀ x ∈ P, ∀ y ∈ Q, s*(exp t*d) ≤ ‖x-y‖) →
        ∃ i, (∀ x ∈ P, exp (-t) • spot ω x ∈ K i ∩ Column f w d) ∧
          ∀ y ∈ Q, exp (-t) • spot ω y ∈ Z i := by
  classical
  let b := s*d/16
  have hb : 0 < b := by unfold b; positivity
  have hbd : s*d = 16*b := by unfold b; ring
  obtain ⟨S,_,hS,hcover⟩ := (isCompact_closedBall (0:ℂ) (4*d)).finite_cover_balls hb
  let F := hS.toFinset
  let I := ↥F.powerset
  let K (i : I) := cells i.val b
  let Y (i : I) := outside i.val (22*d) (8*b)
  let Z (i : I) := outside i.val (20*d) (10*b)
  refine ⟨I,inferInstance,K,Y,Z,?_,?_⟩
  · intro i
    refine ⟨i.val.finite_toSet.isCompact_biUnion (fun c _ => isCompact_closedBall c b),
      outside_open i.val (22*d) (8*b),outside_bound i.val (22*d) (8*b),
      outside_open i.val (20*d) (10*b),outside_bound i.val (20*d) (10*b),?_,?_⟩
    · apply Set.disjoint_left.mpr
      intro z hz hz'
      obtain ⟨c,hc,hz''⟩ := mem_iUnion₂.mp hz
      have h₁ := mem_closedBall.mp hz''
      have h₂ := closure_outside_dist hc hz'
      linarith only [h₁,h₂,hb]
    · intro z hz
      refine ⟨closedBall_subset_ball (by linarith only [hd]) (closure_outside_ball hz),?_⟩
      intro hz'
      obtain ⟨c,hc,hz''⟩ := mem_iUnion₂.mp hz'
      have h₁ := mem_closedBall.mp hz''
      have h₂ := closure_outside_dist hc hz
      linarith only [h₁,h₂,hb]
  · intro f t ω hω hR w _ hw P Q hP hQ hcol hbound hsep
    let p (x : Site) := exp (-t) • spot ω x
    let T := F.filter (fun c => ∃ x ∈ P, dist (p x) c < b)
    let i : I := ⟨T,Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
    refine ⟨i,?_,?_⟩
    · intro x hx
      have hc' := column_normalize hd (hcol x hx)
      obtain ⟨c,hc,hdist⟩ := mem_iUnion₂.mp (hcover (column_ball hd hw hc'))
      have hTc : c ∈ T := Finset.mem_filter.mpr ⟨hS.mem_toFinset.mpr hc,x,hx,mem_ball.mp hdist⟩
      exact ⟨mem_iUnion₂.mpr ⟨c,hTc,ball_subset_closedBall hdist⟩,hc'⟩
    · intro y hy
      have hnorm := spot_normalize_bound hR hω (hbound y hy)
      have hy₀ : y 0 = 0 := hQ y hy
      refine ⟨mem_ball.mpr ((dist_zero_right _).trans_lt (hnorm.trans_lt (by linarith only [hd]))),?_⟩
      intro hc
      obtain ⟨c,hc,hyc⟩ := mem_iUnion₂.mp hc
      obtain ⟨x,hx,hxc⟩ := (Finset.mem_filter.mp (show c ∈ T from hc)).2
      have hgap : s*d ≤ dist (p x) (p y) :=
        spot_normalize_gap ((hP x hx).trans hy₀.symm) (hsep x hx y hy)
      have htri := dist_triangle (p x) c (p y)
      rw [dist_comm c (p y)] at htri
      have hyc' := mem_closedBall.mp hyc
      linarith only [hgap,htri,hxc,hyc',hbd,hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Slit
end
