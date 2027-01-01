module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Sparse.Local
import Mathlib.Tactic.Linarith

/-! Jointly restore the two masks with a price depending only on the residual field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Stress.Fixed NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion
open Equator.Quiet.Profile.Insertion.Frame
open Equator.Quiet.Profile.Price (Paid Packing Hole)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Rigid.Special.Source.Distant (Dose trial)
open Rigid.Special.Source.Insertion (mean_sub)
open Frame.Shell (δ)

namespace Sparse

variable {F : Frame} {g : Primitive.Control} {B d r u v w b M C a q l σ K H G x : ℝ}
    {z : Site} {f k ω : Point 2 → ℝ} {P : Pricing F.ν B} {T : Rate F.ν}
    {S : Shell F.ν B g} {p p' : Hole}

theorem combine (hp : F.Fits p u) (hq : F.Fits p' u)
    (hu : 0 < u) (hρ : 0 < F.ρ) (hl : 1 ≤ F.ρ * exp F.t) (hm₀ : F.ρ ≤ v)
    (hf : PositiveSource f B) (hw₀ : Price.Rate C)
    (h : ∀ D, F.region p.x v \ (p.guard ∪ p'.guard) ⊆ D →
      Price.mean D (F.site (F.blank v p.x f))
        (fun τ => |F.weight (F.between u v p.x p'.x f) τ - 1|) ≤ M)
    (ha : 8*u ≤ dist (F.position p.x) (F.position p'.x))
    (hc : dist (F.position p.x) (F.position p'.x) + 4*u ≤ v) :
    Paid (F.region p.x v) (F.site f)
      (F.mask u p.x f p.value * F.mask u p'.x f p'.value - F.mask v p.x f (p.value * p'.value))
      (C * p.charge * (C * p'.charge) * M) := by
  let I := F.region p.x v
  let S := I \ (p.guard ∪ p'.guard)
  let b : Bool → Hole := fun i => if i then p' else p
  let s : Finset Bool := {false,true}
  let g := F.between u v p.x p'.x f
  let H := F.weight g - 1
  have hv : u ≤ v := by linarith only [hu,ha,hc]
  have hp' : p.guard ⊆ I := (hp.mono hv).inside hρ
  have hq' (w : Site) (hw : w ∈ p'.guard) :
      dist (F.position w) (F.position p.x) + (F.ρ + exp (-F.t)) ≤ v := by
    have he := dist_triangle (F.position w) (F.position p'.x) (F.position p.x)
    rw [dist_comm (F.position p'.x) (F.position p.x)] at he
    linarith only [he,hq.close hw,hc,hu]
  have hqi : p'.guard ⊆ I := by
    intro w hw
    refine (F.moved_iff ..).mpr (le_trans ?_ (Nat.le_ceil _))
    exact mul_le_mul_of_nonneg_right
      (by linarith only [hq' w hw,hρ,(hu.trans_le hv),exp_pos (-F.t)]) (exp_pos _).le
  have hd : Disjoint p.guard p'.guard := by
    refine Finset.disjoint_left.mpr fun w hw hw' => ?_
    have he := dist_triangle (F.position p.x) (F.position w) (F.position p'.x)
    rw [dist_comm (F.position p.x) (F.position w)] at he
    linarith only [he,hp.close hw,hq.close hw',hρ,exp_pos (-F.t),ha,hu]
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
  have hg : PositiveSource g B := (hf.band F p.x hu hv).blank F u p'.x
  have hz := hp.between_cover hq hu hv f
  have hh : IsBoundedObservable H :=
    (covered_weight hρ hg.toCompactSource).sub (.of_continuous continuous_const)
  have hw : ∀ w ∈ I, w ∉ S → F.site (F.blank v p.x f) w = 0 := by
    intro w hi hn
    have he : w ∈ p.guard ∪ p'.guard := Classical.byContradiction fun h =>
      hn (Finset.mem_sdiff.mpr ⟨hi,h⟩)
    rcases Finset.mem_union.mp he with hm | hm
    · exact (hp.mono hv).blank_zero hρ (hu.trans_le hv) w hm
    exact site_hole hρ (hu.trans_le hv) (hq' w hm)
  have hb : DependsOn H (S : Set Site) := fun _ _ e =>
    congrArg (· - 1) (hz.weight_support hρ hg.integrable e)
  have hm : ∀ D, I ⊆ D → Price.mean (Price.remaining D b s) (F.site (F.blank v p.x f))
      (fun σ => |H σ|) ≤ M := by
    intro D hD
    have h₁ : Packing D S b s :=
      ⟨hs.inside.trans hD,fun i hi => (hs.room i hi).trans hD,hs.clear,hs.apart⟩
    exact h _ h₁.subset
  rw [between_mask hρ hu ha hc hf.toCompactSource]
  apply mask_restore hρ hf (covers_removed hρ hl hm₀ p.x f)
  have he := hs.paid hw₀ (site_nonneg hρ (hf.blank F v p.x).nonneg) hw hh hb hm
  have eq : Price.bundle b s H = p.value * p'.value * H := by
    funext σ
    simp [Price.bundle,b,s]
  rw [eq] at he
  simpa only [s,Finset.prod_insert (by decide : false ∉ ({true} : Finset Bool)),
    Finset.prod_singleton] using! he

theorem join (hp : F.Fits p u) (hq : F.Fits p' u)
    (hu : 0 < u) (hr : F.Ready P v)
    (h : Dose F p.x f k B 1 d)
    (ha : 8*u ≤ dist (F.position p.x) (F.position p'.x))
    (hc : dist (F.position p.x) (F.position p'.x) + 4*u ≤ v) :
    Paid (F.region p.x v) (F.site f)
      (F.mask u p.x f p.value * F.mask u p'.x f p'.value - F.mask v p.x f (p.value * p'.value))
      (P.A * p.charge * (P.A * p'.charge) * (d*(expense (8*v)) * P.C)) := by
  have hf := h.source
  refine combine hp hq hu hr.smooth hr.large (hr.radius.trans hr.room) hf P.wall ?_ ha hc
  intro D hD
  have h₀ := hr.segment le_rfl le_rfl hr.small
  have hv : u ≤ v := by linarith only [hu,ha,hc]
  let g := F.between u v p.x p'.x f
  have ht := hp.between_cover hq hu hv k
  have he : F.field g = d • F.field (F.between u v p.x p'.x k) := by
    have hh : g = d • F.between u v p.x p'.x k := by
      unfold g Frame.between Frame.blank
      rw [h.band hu hv (by linarith only [hr.small])]
      ext y
      simp only [Frame.removed,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,mul_assoc]
    rw [hh]
    funext τ
    simp only [Frame.field,Pi.smul_apply,smul_eq_mul,mul_assoc,MeasureTheory.integral_const_mul]
  have hg' : PositiveSource (F.between u v p.x p'.x k) B :=
    (h.trial.band F p.x hu hv).blank F u p'.x
  have hx := (P.field.window rfl hr.smooth
    ⟨by linarith only [hr.positive],hr.small⟩ (by linarith only [h₀.large])
    h₀.local_size (hf.blank F v p.x) hg' (ht.mono Finset.sdiff_subset)
    (ht.mono hD))
  have ht' := Source.Distant.exponential hx h.size
  rw [← he] at ht'
  exact ht'.increment

end Sparse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
