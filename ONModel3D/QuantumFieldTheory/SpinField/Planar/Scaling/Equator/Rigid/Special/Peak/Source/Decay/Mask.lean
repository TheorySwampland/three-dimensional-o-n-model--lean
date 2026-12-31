module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Decay.Ratio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Translate each mask to the exact lattice site. Removing
the two disjoint parts of the source gives the same observable
as evaluating the product in the full background. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Decay

open Filter MeasureTheory Real Set Cloud
open QFTInfra.Foundation (Point Config)
open scoped Topology
open Mixed (Symbol slot)
open Stress.Fixed Stress.Fixed.Construction
open Critical NonGaussian
open Equator.Quiet.Profile.Insertion (Frame CompactSource cut)
open QFTInfra.LatticeMaximalCorrelation renaming shift → moved

variable {F : Frame} {f : Point 2 → ℝ} {r s : ℝ} {p q : Site} {a b : Mask}

def removed (F : Frame) (a : Mask) (p : Site) (f : Point 2 → ℝ) (x : Point 2) :=
  f x * a (x-F.position p)

def masked (F : Frame) (a : Mask) (p : Site) (f : Point 2 → ℝ) (X : Observable) :=
  X * F.weight (-removed F a p f)

def probe (F : Frame) (X : Observable) (k : Symbol) (p : Site) (a : Mask) (f : Point 2 → ℝ) :=
  masked F a p f (moved p (slot F.ν F.t X k))

theorem Shape.compact (h : Shape r a) (hf : CompactSource f) (F : Frame) (p : Site) :
    CompactSource (removed F a p f) := by
  let w (x : Point 2) := a (x-F.position p)
  have hc : Continuous w := h.continuous.comp (continuous_id.sub continuous_const)
  have hb (x : Point 2) : ‖w x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (show 0 ≤ w x from (h.range _).1)]
    exact (h.range _).2
  exact ⟨hf.integrable.mul_bdd hc.aestronglyMeasurable (.of_forall hb),
    show HasCompactSupport (f*w) from hf.compact.mul_right⟩

theorem Shape.probe_bounded (h : Shape r a) (hρ : 0 < F.ρ) (hf : CompactSource f)
    {X : Observable} (hx : IsBoundedObservable X) (k : Symbol) (p : Site) :
    IsBoundedObservable (probe F X k p a f) := by
  have hg := h.compact hf F p
  exact ((Mixed.slot_bounded (ν := F.ν) (t := F.t) hx k).translate p).mul
    (Frame.covered_weight hρ ⟨hg.integrable.neg,hg.compact.neg⟩)

theorem single_eq (F : Frame) (p : Site) (a : Mask) (f : Point 2 → ℝ) :
    perforate (F.position ∘ ![p]) ![a] f = f - removed F a p f := by
  funext x
  simp [perforate,removed,mul_sub]

theorem double_eq (ha : Shape r a) (hb : Shape s b)
    (hpq : 8*r + 8*s ≤ dist (F.position p) (F.position q)) (f : Point 2 → ℝ) :
    perforate (F.position ∘ ![p,q]) ![a,b] f = f - removed F a p f - removed F b q f := by
  funext x
  simp only [perforate,Fin.prod_univ_two,Function.comp_apply,Matrix.cons_val_zero,
    Matrix.cons_val_one,Pi.sub_apply,removed]
  have hh := hpq.trans (dist_triangle _ x _)
  rw [dist_comm (F.position p),dist_eq_norm x (F.position p),
    dist_eq_norm x (F.position q)] at hh
  rcases le_or_gt (8*r) ‖x-F.position p‖ with h|h
  · rw [ha.outer _ h]
    ring
  rw [hb.outer _ (by linarith only [h,hh])]
  ring

theorem probe_one (hρ : 0 < F.ρ) (hf : CompactSource f)
    (X : Observable) (k : Symbol) (p : Site) (ha : Shape r a) :
    F.mean f (probe F X k p a f) =
      F.read f (perforate (F.position ∘ ![p]) ![a] f) (post F X ![k] ![p]) := by
  have he : post F X ![k] ![p] = moved p (slot F.ν F.t X k) := by
    funext σ
    simp [post,Transfer.group,moved]
  rw [he,single_eq,Frame.read_replace hρ (hf.sub (ha.compact hf F p)).integrable
    hf.integrable,sub_right_comm,sub_self,zero_sub]
  rfl

theorem probe_two (hρ : 0 < F.ρ) (hf : CompactSource f)
    (X : Observable) (k l : Symbol) (ha : Shape r a) (hb : Shape s b)
    (hpq : 8*r + 8*s ≤ dist (F.position p) (F.position q)) :
    F.mean f (probe F X k p a f * probe F X l q b f) =
      F.read f (perforate (F.position ∘ ![p,q]) ![a,b] f) (post F X ![k,l] ![p,q]) := by
  have he : post F X ![k,l] ![p,q] = moved p (slot F.ν F.t X k) *
      moved q (slot F.ν F.t X l) := by
    funext σ
    simp [post,Transfer.group,moved,Fin.prod_univ_two]
  have hp := hf.sub (ha.compact hf F p)
  have hq := hp.sub (hb.compact hf F q)
  rw [he,double_eq ha hb hpq,Frame.read_replace hρ hq.integrable hp.integrable,
    Frame.read_replace hρ hp.integrable hf.integrable]
  have hsub (g k : Point 2 → ℝ) : g-k-g = -k := by abel
  rw [hsub,hsub]
  unfold probe masked
  change F.read f f _ = F.read f f _
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Decay
end
