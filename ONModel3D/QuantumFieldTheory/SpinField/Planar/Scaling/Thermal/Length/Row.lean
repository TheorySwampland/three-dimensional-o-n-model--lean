module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Transfer
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat.Extract
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Boundary
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Positive.Heated

/-! Box normalization along a moving sequence of temperatures. A
single subsequence realizes all the mixed moments. The ratio between
the scale factor and the radius vanishes uniformly in a mass window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Decay.Flat
open NonGaussian (betaChi)
open scoped Topology

abbrev Band := ↥(Set.Icc (betaChi / 2) betaChi)

theorem input (β : Band) : NonGaussian.Mesh.Input (XY.freeState β) :=
  NonGaussian.Mesh.planar_input (in_band β.property).1
    (β.property.2.trans NonGaussian.Threshold.betaChi_le_critical)

def row (β : Band) (j : ℕ) : FieldLaw 2 :=
  (XY.freeState β).map (latticeField
    (varianceUnit _ (input β).positive.twoPoint_nonneg) (mesh j))

def scale (j : ℕ) := inverseMesh (mesh j)

def multiplier (β : Band) (j : ℕ) := factor (input β).positive.twoPoint_nonneg j

variable {D : ℝ} {b : ℕ → Band} {u : ℕ → ℕ} {P : FieldLaw 2}

/-- A limit of actual dyadic fields sampled inside the mass window.
The temperatures are allowed to change at every index. -/
def InWindow (D : ℝ) (P : FieldLaw 2) : Prop :=
  ∃ (b : ℕ → Band) (u : ℕ → ℕ), Tendsto u atTop atTop ∧
    (∀ i, (2 : ℝ)^(u i) * m (b i) ≤ D) ∧
    HasFieldLimit atTop (fun i => row (b i) (u i)) P

theorem extract (b : ℕ → Band) (u : ℕ → ℕ) :
    ∃ (k : ℕ → ℕ) (P : FieldLaw 2), StrictMono k ∧
      HasFieldLimit atTop (fun i => row (b (k i)) (u (k i))) P := by
  let S : LatticeFamily := latticeField (fun _ => ⟨1,zero_lt_one⟩)
  have hs : IsRawField S := isLatticeField _
  have he (β : Band) (j : ℕ) :
      law (XY.freeState β) S (varianceUnit _ (input β).positive.twoPoint_nonneg) (mesh j) =
        row β j := by
    unfold row
    rw [← (lattice_scaled hs (varianceUnit _ (input β).positive.twoPoint_nonneg)).eq_latticeField]
    rfl
  obtain ⟨k,P,hk,hl⟩ := box_subseq hs (fun i => input (b i)) (fun i => mesh (u i))
  exact ⟨k,P,hk,by simpa only [Function.comp_apply,he] using hl⟩

theorem grows (hu : Tendsto u atTop atTop) :
    Tendsto (fun n => scale (u n)) atTop atTop := by
  apply tendsto_Ioi_atTop.mpr
  simp only [scale,inverseMesh_mesh]
  exact (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp hu

theorem multiplier_small (hu : Tendsto u atTop atTop)
    (hm : ∀ i, (2 : ℝ)^(u i) * m (b i) ≤ D) :
    Tendsto (fun i => multiplier (b i) (u i) / (scale (u i)).val) atTop (𝓝 0) := by
  have ht : Tendsto (fun i => (2 : ℕ)^(u i)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 2)).comp hu
  have hx := tendsto_susceptibility (fun i => in_band (b i).property) ht
    (fun i => by simpa only [Nat.cast_pow,Nat.cast_two] using hm i : ∀ i,
      (((2 : ℕ)^(u i) : ℕ) : ℝ) * m (b i) ≤ D)
  simp only [multiplier,scale,factor_div]
  exact (Real.tendsto_sqrt_atTop.comp hx).inv_tendsto_atTop

theorem tendsto_reading (hl : HasFieldLimit atTop (fun i => row (b i) (u i)) P)
    (f : RealTest) :
    Tendsto (fun i => reading (input (b i)).positive.twoPoint_nonneg f (u i)) atTop
      (𝓝 (∫ ω, (ω (componentTest 0 f)) ^ 2 ∂P.toMeasure)) := by
  have ht := (hl.2 2 (fun _ => componentTest 0 f)).2.2
  simpa only [mixedMoment, Fin.prod_const, row, (isLatticeField _).power_integral,
    reading] using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
