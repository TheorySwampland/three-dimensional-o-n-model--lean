module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Square

/-! Read the longitudinal spin in a finite site field, using translation to center every probe. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Grid

open Critical NonGaussian StatisticalMechanics Filter MeasureTheory Real Set
open Stress.Fixed Stress.Fixed.Gap
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Equator.Quiet.Profile
open Equator.Quiet.Sphere
open QFTInfra.Foundation (Point)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {a b c : Site → ℝ} {Λ Ω : Finset Site} {i j : Site} {t B C L : ℝ}

def Local (a : Site → ℝ) := ∃ Λ : Finset Site, ∀ i ∉ Λ, a i = 0

def field (a : Site → ℝ) : Observable :=
  fun σ => ∑' i, a i * (σ i).val 0

def tilt (a : Site → ℝ) : Observable := fun σ => exp (field a σ)

def spin (i : Site) : Observable := fun σ => (σ i).val 0

def reading (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : Site → ℝ) (i : Site) :=
  Pressure.tilted ν (tilt a) (spin i)

def center (ν : ProbabilityMeasure (SpinConfiguration 2)) (t : ℝ) (a : Site → ℝ) :=
  reading ν a 0 / amp ν t

theorem Local.eventually (h : Local a) :
    ∀ᶠ Λ : Finset Site in atTop, ∀ i ∉ Λ, a i = 0 := by
  obtain ⟨Ω,ho⟩ := h
  filter_upwards [eventually_ge_atTop Ω] with Λ hΛ i hi
  exact ho i fun he => hi (hΛ he)

theorem field_eq (h : ∀ i ∉ Λ, a i = 0) (σ : SpinConfiguration 2) :
    field a σ = ∑ i ∈ Λ, a i * (σ i).val 0 :=
  tsum_eq_sum fun i hi => by rw [h i hi,zero_mul]

theorem continuous_spin_at (i : Site) : Continuous (spin i) :=
  (EuclideanSpace.proj 0).continuous.comp (PhaseDiagram.continuous_spin 2 i)

theorem Local.continuous (h : Local a) : Continuous (field a) := by
  obtain ⟨Λ,hΛ⟩ := h
  rw [show field a = fun σ => ∑ i ∈ Λ, a i * spin i σ from funext (field_eq hΛ)]
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_spin_at i)

theorem Local.pos (h : Local a) (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    0 < ∫ σ, tilt a σ ∂ν.toMeasure := by
  have hi : Integrable (tilt a) ν.toMeasure := (IsBoundedObservable.of_continuous h.continuous.rexp).integrable ν
  rw [integral_pos_iff_support_of_nonneg (fun x => (show 0 < tilt a x from exp_pos _).le) hi,
    show Function.support (tilt a) = univ from Set.eq_univ_of_forall fun _ => (exp_pos _).ne']
  simp

def shifted (a : Site → ℝ) (i j : Site) := a (i+j)

theorem Local.shifted (h : Local a) (i : Site) : Local (Grid.shifted a i) := by
  obtain ⟨Λ,hl⟩ := h
  refine ⟨Λ.image (fun j => j-i),fun j hj => hl (i+j) fun he => hj ?_⟩
  exact Finset.mem_image.mpr ⟨i+j,he,add_sub_cancel_left ..⟩

open QFTInfra.LatticeMaximalCorrelation (shift)
open Stress.Fixed.Construction.Displacement (shift_mean)

theorem translation (hν : IsFreeBoundaryState betaChi ν) (h : Local a) (i : Site) :
    reading ν a i = reading ν (shifted a i) 0 := by
  have he : tilt a = shift i (tilt (shifted a i)) := by
    funext σ
    apply congrArg exp
    exact ((Equiv.addLeft i).tsum_eq (fun j => a j * (σ j).val 0)).symm
  have hs : spin i = shift i (spin 0) := by
    funext σ
    change (σ i).val 0 = (σ (i+0)).val 0
    rw [add_zero]
  have hw : Measurable (tilt (shifted a i)) := (h.shifted i).continuous.rexp.measurable
  rw [reading,reading,Pressure.tilted,Pressure.tilted,he,hs]
  exact congrArg₂ (· / ·) (shift_mean hν ((continuous_spin_at 0).measurable.mul hw) i)
    (shift_mean hν hw i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Grid
end
