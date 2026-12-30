module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Tilt.Phase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Slit.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Phase.Complex

/-! The moving magnetic phase as a bounded real reading. Integrating
either component gives the corresponding slit matrix element. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Tilt

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Thermal.Exclusion Thermal.Exclusion.Wall
open Wall.Separation.Patch.Density
open Wall.Separation.Patch.Density.Retreat (AtSite Price)
open Stress.Fixed (IsBoundedObservable prediction)
open Selection.Threshold (Fiber)
open scoped Topology

variable {ι : Type} {l : Filter ι} {N : ι → ℕ} {y d B C : ℝ}
    {P : Fiber} {χ ψ : P.Charge} {Q : ι → Pair}
open Critical QFTInfra.Foundation
open Uniqueness (Realizes)
open Wall.Separation (Annulus Window)
open Stiffness.Markov (lower upper)
open Along (Phase Cost flight)
open scoped InnerProductSpace

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {D : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {M : FieldLaw 2} (h : Realizes ν D p u M)
    (hD : IsRawField D) {t δ : ℝ} {g f : Annulus t} {j : ι → ℕ}

open Thermal.Exclusion.Detection.Positive.Cross.Phase (part part_le complex_zero)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Exclusion.Detection.Positive.Disk (project0 origin)
open Thermal.Exclusion.Detection.Positive.Disk.Slit
open Thermal.Exclusion.Detection.Positive.Cross.Ratio (frame step)
open Thermal.Exclusion.Delete.Exterior (Motion System)
open Thermal.Exclusion.Detection.Mixing (RegularHeat pull)

variable {s w : ℝ} {U : Ultrafilter ℕ}

def screen (g f : Annulus t) (s w : ℝ) (e : Bool) (i : ℕ) : Wall.Observable :=
  ⟨fun σ => part e (moved (u i) (signal h g i) (signal h f i) s w σ),
    (part e).continuous.comp (moved_continuous h hD g f s w i)⟩

theorem screen_bound (g f : Annulus t) (s w : ℝ) (e : Bool) (i : ℕ) (σ : Ω) :
    |screen h hD g f s w e i σ| ≤ 1 :=
  (part_le e _).trans (amplitude h g f s w i σ).le

theorem screen_cut (g f : Annulus t) (s w : ℝ) (e : Bool) {i : ℕ} {B : Set Site}
    (hg : Phase B (shifted h g s i)) (hf : Phase B (shifted h f w i)) :
    DependsOn (screen h hD g f s w e i) B :=
  fun _ _ he => congrArg (part e) ((product hg hf).support he)

theorem screen_earlier (g f : Annulus t) (e : Bool) (ht : 0 < t)
    (hs : s < -(9*t)) (hw : w < -(9*t)) :
    ∀ᶠ i in atTop, DependsOn (screen h hD g f s w e i) (lower 2 (-1)) := by
  filter_upwards [earlier h hD g ht hs,earlier h hD f ht hw] with i hg hf
  exact screen_cut h hD g f s w e hg hf

theorem screen_middle (g f : Annulus t) (e : Bool) (ht : 0 < t)
    (hs : s ∈ Set.Ioo (9*t) (11*t)) (hw : w ∈ Set.Ioo (9*t) (11*t))
    (hj : Tendsto j l atTop) :
    Middle l (level (u ∘ j) (4*t)) (level (u ∘ j) (16*t)) (screen h hD g f s w e ∘ j) := by
  filter_upwards [hj.eventually (inside h hD g ht hs),hj.eventually (inside h hD f ht hw)]
    with i hg hf
  exact ⟨cut_mono (mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ 16) ht.le) _,
    screen_bound h hD g f s w e _,screen_cut h hD g f s w e hg hf⟩

def view (j : ι → ℕ) (X Y : ι → Wall.Observable) (g f : Annulus t) (s w : ℝ) (i : ι) :=
  read (u ∘ j) (fun i σ => X i σ * Y i σ) (signal h g ∘ j) (signal h f ∘ j) s w i

theorem part_view (j : ι → ℕ) (X Y : ι → Wall.Observable) (g f : Annulus t)
    (s w : ℝ) (e : Bool) (i : ι) :
    part e (view h j X Y g f s w i) =
      Thermal.Exclusion.Detection.Positive.Disk.Slit.score (X i) (screen h hD g f s w e (j i)) (Y i) := by
  let Z (σ : Ω) := moved (u (j i)) (signal h g (j i)) (signal h f (j i)) s w σ
  have hi : Integrable (fun σ => ((X i σ * Y i σ:ℝ):ℂ) * Z σ) vacuum :=
    ((Complex.continuous_ofReal.comp ((X i).continuous.mul (Y i).continuous)).mul
      (moved_continuous h hD g f s w (j i))).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine ((part e).integral_comp_comm hi).symm.trans (integral_congr_ae (.of_forall fun σ => ?_))
  change part e (((X i σ * Y i σ:ℝ):ℂ) * Z σ) = X i σ * part e (Z σ) * Y i σ
  rw [← Complex.real_smul,map_smul,smul_eq_mul,mul_right_comm]

theorem parts {q v : ι → Wall.Observable} {z x : ι → Wall.Observable}
    {t' : ℝ} {g' f' : Annulus t'} {s' w' : ℝ}
    (he : ∀ e, Tendsto (fun i =>
      Thermal.Exclusion.Detection.Positive.Disk.Slit.score (z i) (screen h hD g' f' s' w' e (j i)) (x i) -
      Thermal.Exclusion.Detection.Positive.Disk.Slit.score (q i) (screen h hD g f s w e (j i)) (v i)) l (𝓝 0)) :
    Tendsto (fun i => view h j z x g' f' s' w' i - view h j q v g f s w i)
      l (𝓝 0) := by
  refine complex_zero fun e => (he e).congr fun i => ?_
  rw [map_sub,part_view h hD,part_view h hD]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Tilt
end
