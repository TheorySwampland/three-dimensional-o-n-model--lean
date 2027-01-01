module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Integral.Test
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The derivative of the magnetic source and a single cell-density
term give integrable marked readings with the same normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Insertion (Frame PositiveSource CompactSource cut cut_mem cut_one cut_zero)
open Rigid.Special.Source.Insertion (bulk cov)
open scoped Topology

variable {F : Frame} {a : Velocity} {x y o : Point 2} {i : Fin 3}
    {f ω : Point 2 → ℝ} {B L D u v r M K H : ℝ}

open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.LatticeMaximalCorrelation (shift_sub)
open Selection.Observation.Estimate.Discrete (Raw)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Rigid.Special.Source.Insertion (point_bounded)

variable {ν : State}
    {U : Raw} {z : Site} {d b e A : ℝ} {X Y : Observable}

open Rigid.Special.Source.Insertion (mean_smul mean_sub mean_add Density)
open Rigid.Special.Source.Lattice (siteAt site_measurable cell_change)
variable {Z : Observable} {ι : Type} {S T : Point 2 → Observable}

theorem Regular.variation_compact (h : Regular B D M f ω) (hν : IsFreeBoundaryState betaChi F.ν)
    (a : Velocity) : CompactSource (variation F a f ω) := by
  have hd := (h.smooth.continuous_fderiv one_ne_zero).clm_apply (value_continuous a)
  have hc := (Rigid.Special.Source.Insertion.continuous_codim hν).comp
    ((continuous_const (y := F.t)).add h.optical.continuous)
  have hm : Continuous (variation F a f ω) :=
    hd.neg.sub ((hc.mul (weight_continuous a)).mul h.smooth.continuous)
  have he : HasCompactSupport (variation F a f ω) := by
    refine HasCompactSupport.of_support_subset_isCompact h.compact fun p hp => ?_
    by_contra ha
    have hf := image_eq_zero_of_notMem_tsupport ha
    have hr : fderiv ℝ f p = 0 :=
      image_eq_zero_of_notMem_tsupport fun ht => ha (tsupport_fderiv_subset ℝ ht)
    exact hp (by simp [variation,hr,hf])
  exact ⟨hm.integrable_of_hasCompactSupport he,he⟩

theorem Test.action (h : Test F f X) (hf : Regular B D M f ω)
    (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ) (a : Velocity) :
    Integral F f X (fun x => f x • effect F a ω x) (F.field (variation F a f ω)) := by
  obtain ⟨hi,he⟩ := average hf hν hρ a h.mark
  refine ⟨fun x => (effect_bounded hρ a ω x).smul _,Frame.covered_field hρ
    (hf.variation_compact hν a),?_,?_⟩
  · simp only [read_smul]
    exact hi
  simp only [read_smul]
  exact he.symm

theorem Test.field (h : Test F f X) (hρ : 0 < F.ρ)
    {φ : Point 2 → ℝ} (hf : CompactSource φ) (hy : IsBoundedObservable Y) :
    Integral F f X (fun x => φ x • (Y * F.point x)) (Y * F.field φ) := by
  have hb : IsBoundedObservable (Y*X) := hy.mul h.mark
  have hi := Density.average hρ hf.integrable h.weight hb
  refine ⟨fun x => (hy.mul (point_bounded hρ x)).smul _,
    hy.mul (Frame.covered_field hρ hf),?_,?_⟩
  · simp only [read,smul_mul_assoc,mean_smul,mul_comm Y (F.point _),mul_assoc]
    exact hi.integrable
  simp only [read,smul_mul_assoc,mean_smul,mul_comm Y (F.point _),mul_comm Y (F.field _),mul_assoc]
  exact hi.value.symm

theorem Test.cells (h : Test F f X) (A : Site → Observable) (s : Finset Site)
    (ha : ∀ z, IsBoundedObservable (A z)) (hs : ∀ z ∉ s, A z = 0) :
    Integral F f X (fun x => A (siteAt F x)) (∑ z ∈ s, ((exp F.t)^3)⁻¹ • A z) := by
  have hb (z) : IsBoundedObservable (((exp F.t)^3)⁻¹ • A z) := (ha z).smul _
  have hi := cell_change F s (fun z => read F f X (A z))
    (fun z hz => by rw [hs z hz,read_zero])
  refine ⟨fun x => ha _,.finsetSum _ hb _,hi.1,?_⟩
  rw [hi.2,h.sum s hb]
  simp only [read_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
