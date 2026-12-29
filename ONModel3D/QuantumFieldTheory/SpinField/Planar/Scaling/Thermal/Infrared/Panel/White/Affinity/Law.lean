module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Recovery.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Recovery.Pin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Recovery.Rotate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Star.Finite
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Charge
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Angular coordinates for a pair of bonds at temperature β. The same partition function normalizes the diagonal and both marginals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Twist
open Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap.Arm (BondState)
open Stress.Fixed.Gap.Arm.Uncolored renaming spin → lattice
open Scaling.Equator.Window.Ramp.Budget.Trial
open Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Shift (Pair Test)
open Scaling.Equator.Window.Ramp.Budget.Trial.Affinity (spin spin_minus_one)
open Exclusion.Delete.Single (likelihood_depends continuous_likelihood)
open Length (in_band)
open Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Recovery (lattice_continuous table_continuous)
open Stress.Fixed.Gap.Arm.Uncolored (coord coord_spin)
open Scaling.Equator.Window.Ramp.Budget.Trial.Affinity (even)
open Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Recovery (diagonal independent shifted separate_shift)

namespace Law

variable {Λ A B U V I O : Finset Site} {F : Pair}
variable (β : Length.Band)

def density (Λ : Finset Site) :=
  graphWeight (Angle.start Λ) (Angle.stop Λ) (fun _ => (β:ℝ))

def total (Λ : Finset Site) := ∫ z, density β Λ z ∂XY.product ↥Λ

theorem density_continuous (Λ : Finset Site) : Continuous (density β Λ) :=
  continuous_graphWeight _ _ _

theorem total_positive (Λ : Finset Site) : 0 < total β Λ :=
  total_pos (density_continuous β Λ) (graphWeight_pos _ _ _)

theorem law (Λ : Finset Site) {f : SpinConfiguration 2 → ℝ} (hf : Continuous f) :
    (∫ σ, f σ ∂(XY.freeLaw β Λ).toMeasure) =
      (∫ a, f (lattice Λ a) * density β Λ a ∂XY.product ↥Λ) / total β Λ := by
  rw [Thermal.Ring.Star.free_average (in_band β.property).1.le Λ hf, XY.angleAverage, XY.partition,
    total, density, Angle.freeGraph_eq Λ (in_band β.property).1.le]
  simp only [Function.comp_apply,Thermal.Ring.Endpoint.spin,
    Stress.Fixed.Construction.ContactGrid.aligned_exterior]
  rfl

theorem diagonal_law (Λ : Finset Site) (hf : Continuous F.uncurry) :
    (∫ σ, F σ σ ∂(XY.freeLaw β Λ).toMeasure) =
      (∫ a, F (lattice Λ a) (lattice Λ a) * density β Λ a ∂XY.product ↥Λ) / total β Λ :=
  law β Λ (hf.comp (continuous_id.prodMk continuous_id))

theorem product_law (Λ : Finset Site) (hf : Continuous F.uncurry) :
    let μ := XY.freeLaw β Λ
    (∫ σ, ∫ τ, F σ τ ∂μ.toMeasure ∂μ.toMeasure) =
      (∫ a, ∫ b, F (lattice Λ a) (lattice Λ b) * (density β Λ a * density β Λ b)
        ∂XY.product ↥Λ ∂XY.product ↥Λ) / (total β Λ)^2 := by
  intro μ
  have hc : Continuous fun σ => ∫ τ, F σ τ ∂μ.toMeasure := by
    simpa only [Measure.restrict_univ] using!
      continuous_parametric_integral_of_continuous (μ := μ.toMeasure) hf isCompact_univ
  refine (law β Λ hc).trans ?_
  rw [sq,← div_div]
  refine congrArg (· / total β Λ) ?_
  rw [← integral_div]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  dsimp only
  have ha : Continuous (F (lattice Λ a)) := hf.comp (continuous_const.prodMk continuous_id)
  rw [law β Λ ha, div_mul_eq_mul_div, ← integral_mul_const]
  refine congrArg (· / total β Λ) ?_
  refine integral_congr_ae (ae_of_all _ fun b => ?_)
  dsimp only
  rw [mul_right_comm,mul_assoc]

variable (u : BondState A) (v : BondState B)

def weighted (F : Pair) : Pair := fun σ τ => kernel β u σ * kernel β v τ * F σ τ

def read (Λ : Finset Site) (u : BondState A) (v : BondState B) (F : Pair)
    (a b : ↥Λ → Circle) := weighted β u v F (lattice Λ a) (lattice Λ b)

theorem continuous_weighted (hf : Test U V F) : Continuous (weighted β u v F).uncurry :=
  (((continuous_likelihood (fun _ => (β:ℝ)) u).comp continuous_fst).mul
    ((continuous_likelihood (fun _ => (β:ℝ)) v).comp continuous_snd)).mul hf.continuous

theorem continuous_read (Λ : Finset Site) (hf : Test U V F) :
    Continuous (read β Λ u v F).uncurry :=
  table_continuous (G := weighted β u v F) (f := lattice Λ) (g := lattice Λ)
    (continuous_weighted β u v hf) (lattice_continuous Λ) (lattice_continuous Λ)

theorem read_left (ha : A ⊆ Λ) (hu : U ⊆ A) (hf : Test U V F)
    (b z w : ↥Λ → Circle) (h : ∀ i ∈ region Λ A, z i = w i) :
    read β Λ u v F z b = read β Λ u v F w b := by
  have hk := sample_depends ha (likelihood_depends (fun _ => (β:ℝ)) u) z w h
  have ht := sample_depends (hu.trans ha) (hf.left (lattice Λ b)) z w
    (fun i hi => h i (region_mono hu hi))
  exact congrArg₂ (· * ·) (congrArg (· * kernel β v (lattice Λ b)) hk) ht

theorem read_right (hb : B ⊆ Λ) (hv : V ⊆ B) (hf : Test U V F)
    (a z w : ↥Λ → Circle) (h : ∀ i ∈ region Λ B, z i = w i) :
    read β Λ u v F a z = read β Λ u v F a w := by
  have hk := sample_depends hb (likelihood_depends (fun _ => (β:ℝ)) v) z w h
  have ht := sample_depends (hv.trans hb) (hf.right (lattice Λ a)) z w
    (fun i hi => h i (region_mono hv hi))
  exact congrArg₂ (· * ·) (congrArg (kernel β u (lattice Λ a) * ·) hk) ht

private theorem neg_coord (i : Fin 2) (z : Circle) : coord i (-z) = -coord i z := by
  unfold coord
  split <;> simp [XY.re,XY.im]

theorem kernel_neg (o : ↥Λ) (hb : B ⊆ Λ) (b : ↥Λ → Circle) :
    kernel β v (lattice Λ (-b)) = kernel β v (lattice Λ b) := by
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun e _ => ?_
  obtain ⟨hx,hy⟩ := XY.Current.mem_internal.mp e.property
  simp only [Exclusion.Delete.Bond.opening,coord_spin o (hb hx),coord_spin o (hb hy),
    Pi.neg_apply,neg_coord,neg_mul_neg]

theorem read_neg (o : ↥Λ) (hb : B ⊆ Λ) (hv : V ⊆ B) (hf : Test U V F)
    (a b : ↥Λ → Circle) : read β Λ u v F a (-b) = read β Λ u v F a b := by
  have he : F (lattice Λ a) (lattice Λ (-b)) =
      F (lattice Λ a) (Relay.turn (-1) (lattice Λ b)) := by
    apply hf.right
    intro x hx
    have hi := hb (hv hx)
    rw [lattice,Relay.turn,lattice,fillRegion,fillRegion,dite_eq_left hi,dite_eq_left hi]
    change XY.point.symm ((-b) ⟨x,hi⟩) =
      XY.point.symm (-1 * XY.point (XY.point.symm (b ⟨x,hi⟩)))
    rw [Homeomorph.apply_symm_apply]
    exact congrArg XY.point.symm (congrFun (spin_minus_one b) ⟨x,hi⟩).symm
  unfold read weighted
  rw [kernel_neg β v o hb,he,hf.neg_right]


def primary (Λ : Finset Site) (u : BondState A) (v : BondState B) (F : Pair) (w z : Circle) :=
  ∫ a, ∫ b, read β Λ u v F (spin w a) (spin z b) *
    even (region Λ A) (region Λ B) (density β Λ) a (spin (w⁻¹*z) b)
      ∂XY.product ↥Λ ∂XY.product ↥Λ

def independentWeight (Λ : Finset Site) (u : BondState A) (v : BondState B) (F : Pair)
    (w z : Circle) :=
  ∫ a, ∫ b, read β Λ u v F (spin w a) (spin z b) *
    (pinned (region Λ A) (density β Λ) a * pinned (region Λ B) (density β Λ) b)
      ∂XY.product ↥Λ ∂XY.product ↥Λ

theorem coupled_eq (w z : Circle) (o : ↥Λ) (ha : A ⊆ Λ) (hb : B ⊆ Λ)
    (hu : U ⊆ A) (hv : V ⊆ B) (hd : Disjoint A B) (hf : Test U V F) :
    coupled β (XY.freeLaw (β:ℝ) Λ) u v F = primary β Λ u v F w z / total β Λ := by
  have he := diagonal (region_disjoint hd) (density_continuous β Λ)
    (continuous_read β u v Λ hf) (read_left β u v ha hu hf) (read_right β u v hb hv hf)
  have hm := shifted (region Λ A) (region Λ B) (Angle.start Λ) (Angle.stop Λ)
    (fun _ => (β:ℝ)) w z (continuous_read β u v Λ hf) (read_neg β u v o hb hv hf)
  exact (diagonal_law β Λ (continuous_weighted β u v hf)).trans
    (congrArg (· / total β Λ) (he.trans hm))

theorem separate_eq (w z : Circle) (ha : A ⊆ Λ) (hb : B ⊆ Λ)
    (hu : U ⊆ A) (hv : V ⊆ B) (hf : Test U V F) :
    separate β (XY.freeLaw (β:ℝ) Λ) u v F = independentWeight β Λ u v F w z / (total β Λ)^2 := by
  have he := independent (density_continuous β Λ) (continuous_read β u v Λ hf)
    (read_left β u v ha hu hf) (read_right β u v hb hv hf)
  have hm := separate_shift (region Λ A) (region Λ B) (Angle.start Λ) (Angle.stop Λ)
    (fun _ => (β:ℝ)) w z (read β Λ u v F)
  exact (product_law β Λ (continuous_weighted β u v hf)).trans
    (congrArg (· / (total β Λ)^2) (he.trans hm))

end Law

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity
end
