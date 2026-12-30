module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Common
import Mathlib.Tactic.Linarith

/-! Cut the two disjoint prediction guards before estimating the
common source increment. Only its field outside both guards enters
the exponential estimate on the remaining graph. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Real Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Price (Hole Paid Packing)

variable {F : Frame} {B u v : ℝ} {P : Pricing F.ν B} {f : Point 2 → ℝ}
    {p q : Hole} {X Y : Observable}

theorem Fits.paid_join (hp : F.Fits p u) (hq : F.Fits q u)
    (hu : 0 < u) (hr : F.Ready P v) (hf : PositiveSource f B)
    (ha : 8*u ≤ dist (F.position p.x) (F.position q.x))
    (hc : dist (F.position p.x) (F.position q.x) + 4*u ≤ v) :
    Paid (F.region p.x v) (F.site f)
      (F.mask u p.x f p.value * F.mask u q.x f q.value - F.mask v p.x f (p.value * q.value))
      (P.A * p.charge * (P.A * q.charge) * (expense (8*v) * P.C)) := by
  let I := F.region p.x v
  let S := I \ (p.guard ∪ q.guard)
  let b : Bool → Hole := fun i => if i then q else p
  let s : Finset Bool := {false,true}
  let g := F.between u v p.x q.x f
  let H := F.weight g - 1
  have hv : u ≤ v := by linarith only [hu,ha,hc]
  have hp' : p.guard ⊆ I := (hp.mono hv).inside hr.smooth
  have hq' (w : Site) (hw : w ∈ q.guard) :
      dist (F.position w) (F.position p.x) + (F.ρ + exp (-F.t)) ≤ v := by
    have he := dist_triangle (F.position w) (F.position q.x) (F.position p.x)
    rw [dist_comm (F.position q.x) (F.position p.x)] at he
    linarith only [he,hq.close hw,hc,hu]
  have hqi : q.guard ⊆ I := by
    intro w hw
    refine (F.moved_iff ..).mpr (le_trans ?_ (Nat.le_ceil _))
    exact mul_le_mul_of_nonneg_right
      (by linarith only [hq' w hw,hr.smooth,hr.positive,exp_pos (-F.t)]) (exp_pos _).le
  have hd : Disjoint p.guard q.guard := by
    refine Finset.disjoint_left.mpr fun w hw hw' => ?_
    have he := dist_triangle (F.position p.x) (F.position w) (F.position q.x)
    rw [dist_comm (F.position p.x) (F.position w)] at he
    linarith only [he,hp.close hw,hq.close hw',hr.smooth,exp_pos (-F.t),ha,hu]
  have hs : Packing I S b s := by
    refine ⟨Finset.sdiff_subset,?_,?_,?_⟩
    · intro i _
      cases i
      · exact hp'
      · exact hqi
    · intro i _
      refine Finset.disjoint_left.mpr fun w hw hw' => (Finset.mem_sdiff.mp hw).2 ?_
      cases i
      · exact Finset.mem_union_left _ hw'
      · exact Finset.mem_union_right _ hw'
    · intro i _ j _ hij
      cases i <;> cases j
      · exact (hij rfl).elim
      · exact hd
      · exact hd.symm
      · exact (hij rfl).elim
  have hg : PositiveSource g B := (hf.band F p.x hu hv).blank F u q.x
  have hz := hp.between_cover hq hu hv f
  have hh : IsBoundedObservable H :=
    (covered_weight hr.smooth hg.toCompactSource).sub (.of_continuous continuous_const)
  have hw : ∀ w ∈ I, w ∉ S → F.site (F.blank v p.x f) w = 0 := by
    intro w hi hn
    have he : w ∈ p.guard ∪ q.guard := Classical.byContradiction fun h =>
      hn (Finset.mem_sdiff.mpr ⟨hi,h⟩)
    rcases Finset.mem_union.mp he with hm | hm
    · exact (hp.mono hv).blank_zero hr.smooth hr.positive w hm
    exact site_hole hr.smooth hr.positive (hq' w hm)
  have hb : DependsOn H (S : Set Site) := fun _ _ e =>
    congrArg (· - 1) (hz.weight_support hr.smooth hg.integrable e)
  have hm : ∀ D, I ⊆ D → Price.mean (Price.remaining D b s) (F.site (F.blank v p.x f))
      (fun σ => |H σ|) ≤ expense (8*v) * P.C := by
    intro D hD
    have h₀ := hr.segment le_rfl le_rfl hr.small
    have h₁ : Packing D S b s :=
      ⟨hs.inside.trans hD,fun i hi => (hs.room i hi).trans hD,hs.clear,hs.apart⟩
    exact (P.field.window rfl hr.smooth
      ⟨by linarith only [hr.positive],hr.small⟩ (by linarith only [h₀.large])
      h₀.local_size (hf.blank F v p.x) hg (hz.mono Finset.sdiff_subset)
      (hz.mono h₁.subset)).increment
  rw [between_mask hr.smooth hu ha hc hf.toCompactSource]
  apply mask_restore hr.smooth hf (covers_removed hr.smooth hr.large
    (hr.radius.trans hr.room) p.x f)
  have he := hs.paid P.wall (site_nonneg hr.smooth (hf.blank F v p.x).nonneg) hw hh hb hm
  have eq : Price.bundle b s H = p.value * q.value * H := by
    funext σ
    simp [Price.bundle,b,s]
  rw [eq] at he
  simpa only [s,Finset.prod_insert (by decide : false ∉ ({true} : Finset Bool)),
    Finset.prod_singleton] using! he

theorem Ready.paid_join (hr : F.Ready P u) (hv : 8*v ≤ 1) (hf : PositiveSource f B)
    (hx : IsBoundedObservable X) (hy : IsBoundedObservable Y)
    (hs : DependsOn X (box (Count.inner (exp F.t) u) : Set Site))
    (ht : DependsOn Y (box (Count.inner (exp F.t) u) : Set Site))
    (z : Site) (ha : 8*u ≤ ‖F.position z‖) (hc : ‖F.position z‖ + 4*u ≤ v) :
    Paid (F.region 0 v) (F.site f)
      (F.mask u 0 f (shift 0 X) * F.mask u z f (shift z Y) -
        F.mask v 0 f (shift 0 X * shift z Y))
      (P.A * prediction X (Count.inner (exp F.t) u) *
        (P.A * prediction Y (Count.inner (exp F.t) u)) * (expense (8*v) * P.C)) := by
  have huu : u ≤ v := by linarith only [ha,hc,hr.positive]
  have h := hr.segment le_rfl huu hv
  obtain ⟨_,hp⟩ := h.fits le_rfl 0 hx hs
  obtain ⟨_,hq⟩ := h.fits le_rfl z hy ht
  have he : dist (F.position 0) (F.position z) = ‖F.position z‖ := by
    rw [position_zero,dist_zero_left]
  exact hp.paid_join hq hr.positive (hr.extend huu hv) hf (ha.trans_eq he.symm)
    ((congrArg (· + 4*u) he).trans_le hc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
