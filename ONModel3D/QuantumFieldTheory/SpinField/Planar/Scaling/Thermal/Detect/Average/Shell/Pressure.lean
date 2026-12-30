module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Pressure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Restore.Curtain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Pulse.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Resolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Bill
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Fisher.Pulse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Local
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Pointwise and total prediction costs on the actual moving shell, in
every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Shell

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open Budget.Trial
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open NonGaussian
open scoped ENNReal

variable {ν : Channel.State} {n B J p q s : ℕ} {M δ m X α C : ℝ}
    {a : Budget.Plan.Reserve α J} {i : Fin n} {A : Finset Magnetic.Tag} {V : Finset Site}

namespace Problem
open Scaling.Equator.Window.Ramp.Shell.Problem

variable (g : Problem n M δ m B)

theorem info_nonneg (X : ℝ) (hb : 0 < B) (hδ : 0 < δ) (i : Fin n) (u : Fin n → ℝ) :
    0 ≤ (Problem.info β g) X i.val u :=
  (submodular ((Problem.resamples (β := β) g) hb) X).cmi_nonneg_of_disjoint
    (truth_disjoint (g.cost_order hδ i).1)

theorem pressure (hx : 0 < X) (hb : 0 < B) (hδ : 0 < δ) (hM : 0 < M) (hL : 0 < g.L)
    {u : Fin n → ℝ} (hu : u ∈ Stress.Fixed.Construction.Mesh.Height.Minimum.cube (Fin n)) (hv : V ⊆ g.center i)
    (ha : ∀ j ∈ A, j.2.1 ⊆ V) :
    (∀ x ∈ V, IntegrableOn (fun t => Budget.Plan.Pulse.price β (Problem.μ β g) X g.W g.J g.P (g.record i u t) A x)
      (Set.Icc (0:ℝ) 1)) ∧
    ∑ x ∈ V, (∫ t in Set.Icc (0:ℝ) 1, Budget.Plan.Pulse.price β (Problem.μ β g) X g.W g.J g.P (g.record i u t) A x) ≤
      6 * (2 * (M*X/g.L) * (Problem.info β g) X i.val u) := by
  let b := M*X/g.L
  let D := (g.seen i.val u).toRight
  let F := fun t => (g.Y (Function.update u i t)).weight
  let D' := fun t => D ∪ (Panel.mk (g.ring i) (F t)).read.toRight
  have hd : ∀ j ∈ D, j.1 ∈ g.W :=
    fun j hj => g.seen_local i.val u (mem_image_of_mem (Sum.elim id Prod.fst) (mem_toRight.mp hj))
  have hw : g.ring i ⊆ g.W := (g.ring_outer hδ i).trans sdiff_subset
  have hg : V ⊆ g.ring i := hv.trans (g.middle_seen hδ i)
  have hb' : 0 ≤ b := by unfold b; positivity
  have hi := (Problem.info_nonneg (β := β) g) X hb hδ i u
  have h₁ : ∀ᵐ t ∂volume.restrict (Set.Icc (0:ℝ) 1),
      Fisher.curve (g.color i) (g.initialWeight X i u) (g.velocity X i) t =
        Budget.Plan.Fisher.input X ⟨g.ring i,F t⟩ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact funext fun z => funext (g.curve_eq X i hu ht z)
  have h₂ : ∀ᵐ t ∂volume.restrict (Set.Icc (0:ℝ) 1),
      Disjoint D (Panel.mk (g.ring i) (F t)).read.toRight := by
    refine ae_of_all _ fun t => disjoint_left.mpr fun j hj hj' => ?_
    exact g.fresh_current i u (Function.update u i t) j hj
      (Budget.Plan.Fisher.site_mem (Y := g.current i (Function.update u i t)) hj')
  have ht (z : g.Coordinates i) : Fisher.marker V z ≤ b * (g.L / M / X) := by
    rw [show b * (g.L / M / X) = 1 by unfold b; field_simp]
    unfold Fisher.marker
    split <;> simp
  have hs (z : g.Coordinates i) (hz : z.1.val ∉ g.center i) : Fisher.marker V z = 0 :=
    ite_eq_right (fun h => hz (hv h))
  have hm := (Problem.magneticPrice_le (β := β) g) hx.le hb hδ hu (fun j hj => (ha j hj).trans hv)
    hb' (Fisher.marker V) ht hs
  rw [amount,← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*b)] at hm
  obtain ⟨hi',hc⟩ := Fisher.price_budget X ((Problem.resamples (β := β) g) hb) g.jin g.P_local hd
    (fun j hj => (ha j hj).trans (hg.trans hw)) hw hg (g.color i) (fun _ _ => rfl)
    (g.initialWeight X i u) (g.velocity X i) F h₁ h₂ (by positivity : 0 ≤ 2*b*(Problem.info β g) X i.val u) hm
  have he (x : Site) : (fun t => Budget.Plan.Pulse.price β (Problem.μ β g) X g.W g.J g.P (g.record i u t) A x) =ᵐ[
      volume.restrict (Set.Icc (0:ℝ) 1)] (fun t => Budget.Plan.Pulse.price β (Problem.μ β g) X g.W g.J g.P (D' t) A x) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht'
    exact congrArg (fun d => Budget.Plan.Pulse.price β (Problem.μ β g) X g.W g.J g.P d A x) (g.report_tags i hu ht')
  refine ⟨fun x hx => (hi' x hx).congr (he x).symm, ?_⟩
  exact (sum_congr rfl fun x _ => integral_congr_ae (he x)).le.trans hc

end Problem

namespace Draw
open Scaling.Equator.Window.Ramp.Shell.Draw

variable [Coupling β] {g : Problem n M δ m B} {hδ : 0 < δ} (w : Draw β g hδ i ν a C p q s)

theorem reciprocal (hν : Row β ν) (hb : 0 < B) :
    boxSum ν B / g.L ≤
      2 * C^2 * (boxSum ν g.R / Budget.Plan.Scale.precision w.t.α ν g.R w.t.r) := by
  have hL : 0 < g.L := zero_lt_two.trans_le w.selected.large
  have hk := Budget.Plan.Scale.precision_pos hν w.t.α w.t.resolution.inner (hb.trans_le g.unit_le)
  have h₀ := w.lower_rate hν hb
  rw [← mul_div_assoc,div_le_div_iff₀ (hν.boxSum_pos _) (hν.boxSum_pos _)] at h₀
  rw [div_le_iff₀ hL,← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hk]
  exact le_trans (le_of_eq (mul_comm _ _)) (h₀.trans_eq (by ring))

theorem control (hν : Row β ν) (hb : 0 < B) (hM : 0 < M)
    {u : Fin n → ℝ} (hu : u ∈ Stress.Fixed.Construction.Mesh.Height.Minimum.cube (Fin n)) (ha : ∀ j ∈ A, j.2.1 ⊆ w.W) :
    let X := boxSum ν B
    (∀ x ∈ w.W, IntegrableOn (fun t => Budget.Plan.Pulse.price β (Problem.μ β g) X g.W g.J g.P (g.record i u t) A x)
      (Set.Icc (0:ℝ) 1)) ∧
    ∑ x ∈ w.W, (∫ t in Set.Icc (0:ℝ) 1, Budget.Plan.Pulse.price β (Problem.μ β g) X g.W g.J g.P (g.record i u t) A x) ≤
      (24*M*C^2 * (Problem.info β g) X i.val u) * (boxSum ν g.R / Budget.Plan.Scale.precision w.t.α ν g.R w.t.r) := by
  intro X
  have hL : 0 < g.L := zero_lt_two.trans_le w.selected.large
  obtain ⟨hi,hc⟩ := (Problem.pressure (β := β) g) (hν.boxSum_pos B) hb hδ hM hL hu w.center ha
  have hs := (Problem.info_nonneg (β := β) g) X hb hδ i u
  refine ⟨hi,hc.trans ?_⟩
  have he := mul_le_mul_of_nonneg_left (w.reciprocal hν hb)
    (by positivity : 0 ≤ 12*M*(Problem.info β g) X i.val u)
  unfold X at he ⊢
  exact le_trans (le_of_eq (by ring)) (he.trans_eq (by ring))

end Draw

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell.Restore

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Shell Scaling.Equator.Window.Ramp.Shell.Restore

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics Finset UniqueCFT.Entropy
open Budget.Trial Budget.Trial.Substitute
open Magnetic (old localH labels)
open Bridge (tags)


variable {μ : Channel.State} {X : ℝ} {U W T J P L Q : Finset Site}
    {A : Finset Magnetic.Tag} {D : Finset White.Tag} {Y₀ Y B : Panel}

theorem curtain (hμ : ResamplesWindow β U μ) (hp : Disjoint P W)
    (hj : J ⊆ L) (hl : L ⊆ J ∪ W) (ha : ∀ j ∈ A, j.2.1 ⊆ W)
    (hd : Bridge.tags Y₀ ⊆ D) (hw : ∀ j ∈ D, j ∉ Bridge.tags Y₀ → j.1 ∈ W) (hq : Q ⊆ W) :
    cmi (Magnetic.localH μ X U) (Magnetic.old (truth P)) (Magnetic.labels (White.labels L D) A) (Magnetic.old (truth Q)) ≤
      cmi (Shell.H μ X U) (truth P) (truth J ∪ Y₀.read) (truth W) := by
  have he : White.labels J (Bridge.tags Y₀) ∪ White.labels (L \ J) (D \ Bridge.tags Y₀) = White.labels L D := by
    rw [← Budget.Centered.labels_union,union_sdiff_of_subset hj,union_sdiff_of_subset hd]
  have h₁ : L \ J ⊆ W := by
    intro x hx
    obtain ⟨hx',h⟩ := mem_sdiff.mp hx
    exact (mem_union.mp (hl hx')).resolve_left h
  have h₂ : ∀ j ∈ D \ Bridge.tags Y₀, j.1 ∈ W :=
    fun j hj => hw j (mem_sdiff.mp hj).1 (mem_sdiff.mp hj).2
  have h₃ : White.labels J (Bridge.tags Y₀) = truth J ∪ Y₀.read := by rw [White.labels,Bridge.tags_read]
  rw [← he,h₃,Magnetic.labels,Magnetic.old_union,union_assoc]
  exact Budget.Plan.Grid.curtain hμ hp (Magnetic.inside_record h₁ h₂ ha) hq

theorem restored_wall (hμ : ResamplesWindow β U μ) (hp : Disjoint P W)
    (hj : J ⊆ L) (hl : L ⊆ J ∪ W) (ha : ∀ j ∈ A, j.2.1 ⊆ W)
    (hy : Y.support ⊆ W) (hy' : Disjoint Y₀.support W) (ht : T ⊆ W)
    (hb : B.support ⊆ W) (hq : Q ⊆ W) :
    cmi (Magnetic.localH μ X U) (Magnetic.old (truth P))
      (Magnetic.labels (White.labels L (remain Y₀ Y T ∪ B.read.toRight)) A) (Magnetic.old (truth Q)) ≤
      cmi (Shell.H μ X U) (truth P) (truth J ∪ Y₀.read) (truth W) := by
  refine curtain hμ hp hj hl ha ((kept hy' ht Y).trans subset_union_left) ?_ hq
  intro j h hd
  rcases mem_union.mp h with hu | hu
  · exact hy (Restore.site ((mem_union.mp (mem_filter.mp hu).1).resolve_left hd))
  rw [← Bridge.tags_read] at hu
  exact hb (Restore.site (by simpa using hu : j ∈ Bridge.tags B))

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell.Restore
end
