module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Word.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Word.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Free
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Identity

/-! A remote identified block costs a single pin comparison for the entire neutral observable. Translating back leaves one isometric copy in the same free state, with reversed signs on all its labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram NonGaussian Bridge.Arm
open NonGaussian.Relative.Weak (State)
open Dipole.Label (labels_append)
open Current.Twist.Row.Label (free_shift)
open Thermal.Ring (identify)
open Ring.Patch (oneRoot)
open Stress.Fixed.Construction.WallGate (exteriorPin)
open Critical (mem_box_norm)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open Arrival (place place_eq)
open Ring.Lattice.Certificate renaming phase → spinPhase

namespace Word

variable {s N : ℕ} {w : Site} {X Y : List Site}

private theorem labels_eq (σ τ : SpinConfiguration 2)
    (h : Set.EqOn σ τ (↑(window w s) : Set Site)) (hx : ∀ x ∈ X, x ∈ box (3*s)) :
    labels X (spinPhase σ ∘ (w+·)) = labels X (spinPhase τ ∘ (w+·)) := by
  induction X with
  | nil => rfl
  | cons a X ih =>
    have ha : w+a ∈ window w s := Finset.mem_image_of_mem _ (hx a List.mem_cons_self)
    rw [labels_cons,ContinuousMonoidHom.mul_apply,ContinuousMonoidHom.mul_apply,
      ih (fun x hx' => hx _ (List.mem_cons_of_mem a hx'))]
    exact congrArg (· * labels X (spinPhase τ ∘ (w+·))) (congrArg XY.point (h ha))

theorem local_signal (hx : ∀ x ∈ X, x ∈ box (3*s)) (hy : ∀ y ∈ Y, y ∈ box (3*s)) :
    Ring.Lattice.Certificate.Local (window w s)
      (signal (relabel (w+·) (labels X / labels Y))) := by
  intro σ τ h
  change ((labels X (spinPhase σ ∘ (w+·)) / labels Y (spinPhase σ ∘ (w+·)) : Circle) : ℂ) =
    ((labels X (spinPhase τ ∘ (w+·)) / labels Y (spinPhase τ ∘ (w+·)) : Circle) : ℂ)
  rw [labels_eq σ τ h hx,labels_eq σ τ h hy]

theorem shift_word (β : Band) (n : Normal) (k : ℤ) (w : Site) (X Y : List Site) :
    Ring.Lattice.Certificate.echo (XY.freeState β) n k
      (signal (relabel (w+·) (labels X / labels Y))) =
        Dipole.corr (XY.freeState β)
          (labels (X ++ Y.map (mirror w n k)) / labels (Y ++ X.map (mirror w n k))) := by
  have he (p : XY.Charge Site) : relabel (n.mirror k) (relabel (w+·) p) =
      relabel (w+·) (relabel (mirror w n k) p) := by
    apply DFunLike.ext
    intro θ
    rw [relabel_apply,relabel_apply,relabel_apply,relabel_apply]
    exact congrArg p (funext fun x => congrArg θ (shift w n k x).symm)
  rw [echo_eq,he,← map_div,free_shift,labels_append,labels_append,map_div,
    relabel_labels,relabel_labels]
  congr 1
  apply Additive.ofMul.injective
  simp only [ofMul_mul,ofMul_div]
  abel

private theorem transport (h : ∀ x ∈ box (3*s), w+x ∈ box N)
    (hx : ∀ x ∈ X, x ∈ box (3*s)) (hy : ∀ y ∈ Y, y ∈ box (3*s)) :
    relabel Subtype.val (relabel (place N w) (labels X / labels Y)) =
      relabel (w+·) (labels X / labels Y) := by
  simp only [map_div,relabel_labels,List.map_map]
  rw [List.map_congr_left (f := Subtype.val ∘ place N w) (g := (w+·))
    (fun x hx' => place_eq h x (hx x hx')),
    List.map_congr_left (f := Subtype.val ∘ place N w) (g := (w+·))
      (fun y hy' => place_eq h y (hy y hy'))]

theorem uniform (ht : Current.BoundedTwist) :
    ∃ C ≥ (1:ℝ), ∀ (β : Band) (N l s : ℕ), 20 ≤ l →
      ∀ R : Finset ↥(box N), R.Nontrivial → ∀ w, Remote.Located (oneRoot R) w (l*s) →
      (∀ x ∈ box (l*s), w+x ∈ box N) → ∀ q, q ≤ 1 →
      Copy (XY.freeState β)
        (identify (Bridge.freeGraph (in_band β.property).1.le (box N)) (oneRoot R))
        q (oneRoot R ∘ place N w) (box (3*s)) (18*s) C := by
  obtain ⟨C,_,hp⟩ := exteriorPin ht
  refine ⟨max C 1,le_max_right ..,?_⟩
  intro β N l s hl R hR w hloc hroom q hq
  obtain ⟨c,r,hr,hc,hj⟩ := hloc.block hR
  have hB (y) (hy : y ∈ R.image Subtype.val) : ‖y-c‖ ≤ 2*(r:ℝ) := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy
    exact (mem_box_norm.mp (hc u hu)).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) one_le_two)
  obtain ⟨n,k,hs,ho,hfar⟩ := plane hl hB hj
  have hb := in_band β.property
  refine ⟨mirror w n k,iso w n k,hfar,pair hb w n k,?_⟩
  intro X Y hxy hx hy
  let P := place N w
  let g := Bridge.freeGraph hb.1.le (box N)
  let G := identify g (oneRoot R)
  let p := labels X / labels Y
  have hh : ∀ x ∈ box (3*s), w+x ∈ box N :=
    fun _ hx => hroom _ (Critical.Cut.box_subset (Nat.mul_le_mul_right s (by omega)) hx)
  have he := transport hh hx hy
  have ha : Ring.Lattice.Certificate.Local (window w s)
      (signal (relabel Subtype.val (relabel P p))) := by
    rw [show relabel Subtype.val (relabel P p) = _ from he]
    exact local_signal hx hy
  have hw := hard_bound hp hb hr c R ((neutral hxy).reindex P) ha hs hB ho
  rw [show relabel Subtype.val (relabel P p) = _ from he,shift_word] at hw
  have hm : (State.ofGraph G q (oneRoot R ∘ P)).read p ≤ hard g R (relabel P p) := by
    have h := FixedCenter.Four.Word.fourier_mono G.charge (G.weaken_nonneg q)
      (G.weaken_mono hq) (relabel (oneRoot R ∘ P) p)
    rw [Bridge.Graph.weaken_one] at h
    exact h
  exact ((pow_le_pow_left₀ ((State.ofGraph G q (oneRoot R ∘ P)).nonneg p) hm 2).trans hw).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) ((Return.Active.band β).corr_nonneg _))

end Word
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
