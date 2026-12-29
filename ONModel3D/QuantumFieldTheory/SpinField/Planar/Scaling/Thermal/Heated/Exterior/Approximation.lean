module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Replacement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Wall

/-! Local approximations for product readings. A single approximation
at unit accuracy bounds the original prediction for the whole tail.
All finer tests are allowed to have their own pointwise amplitudes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior

open Critical Filter Finset MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open QFTInfra.Lattice.MaximalCorrelation (translate)
open Dose.Prediction (Clear)
open scoped Topology

variable {I : Type} [Fintype I] [DecidableEq I]
    {ν : Bond.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {u : ℕ → ℕ} {hu : ∀ i, 0 < u i} {a B C ε : ℝ} {F : Bond.Test}
    {V : ℕ → Observable} {W : I → ℕ → Observable} {z : ℕ → I → Site}

def shade (ν : Bond.State) (hS : IsRawField S) (p : RealTest)
    (u : ℕ → ℕ) (hu : ∀ i, 0 < u i) (F : Bond.Test) (i : ℕ) : Observable :=
  Bond.sample ν hS p (reciprocal (u i) (hu i)) F

def Approx (ν : Bond.State) (hS : IsRawField S) (p : RealTest)
    (u : ℕ → ℕ) (hu : ∀ i, 0 < u i) (a : ℝ) (V : ℕ → Observable) (ε : ℝ) (F : Bond.Test) :
    Prop :=
  ∀ᶠ i in atTop, Local ⌊a * (u i : ℝ)⌋₊ (shade ν hS p u hu F i) ∧
    prediction (V i - shade ν hS p u hu F i) ⌊a * (u i : ℝ)⌋₊ ≤ ε

theorem floor_large (ht : Tendsto u atTop atTop) (ha : 0 < a) :
    Tendsto (fun i => ⌊a * (u i : ℝ)⌋₊) atTop atTop :=
  tendsto_nat_floor_atTop.comp
    ((tendsto_natCast_atTop_atTop.comp ht).const_mul_atTop ha)

theorem Approx.bounded (ht : Tendsto u atTop atTop) (ha : 0 < a)
    (hf : ∀ᶠ i in atTop, Local ⌊a * (u i : ℝ)⌋₊ (V i))
    (h : Approx ν hS p u hu a V 1 F) :
    ∀ᶠ i in atTop, prediction (V i) ⌊a * (u i : ℝ)⌋₊ ≤ ‖F‖ + 1 := by
  filter_upwards [hf,h,(floor_large ht ha).eventually (eventually_gt_atTop 0)]
    with i hi hj hr
  let G := shade ν hS p u hu F i
  let r := ⌊a * (u i : ℝ)⌋₊
  have hg : IsBoundedObservable G := hj.1.1
  have hb : prediction G r ≤ ‖F‖ := by
    refine (prediction_le_integral hr hg.1 (hg.integrable _)).trans ?_
    simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono (hg.integrable (freeCube r)).abs (integrable_const (‖F‖)) (fun σ =>
        (Real.norm_eq_abs (G σ)).symm.le.trans (F.norm_coe_le_norm _))
  have he := prediction_add_le hg (hi.sub hj.1).1 r
  rw [add_sub_cancel] at he
  exact he.trans (add_le_add hb hj.2)

def scoreAt (ν : Bond.State) (z : ℕ → I → Site) (W : I → ℕ → Observable) (n : ℕ) :=
  moment ν (z n) (fun j => W j n)

def replacementCost (I : Type) [Fintype I] (C B ε : ℝ) :=
  (Fintype.card I : ℝ) * (C * ε * (C * (B+ε)) ^ (Fintype.card I - 1))

theorem tendsto_replacementCost (I : Type) [Fintype I] (C B : ℝ) :
    Tendsto (replacementCost I C B) (𝓝 0) (𝓝 0) := by
  have h : Continuous (replacementCost I C B) := by unfold replacementCost; fun_prop
  simpa [replacementCost] using h.tendsto 0

theorem approximate (hν : IsFreeBoundaryState betaChi ν)
    (ht : Tendsto u atTop atTop) (ha : 0 < a)
    (hC : 0 < C) (hc : ∀ r : ℕ, 2 ≤ r →
      Cost betaChi (box (4*r)) (box r) (cubeWall (4*r)) C)
    (hz : ∀ᶠ i in atTop, Clear (z i) (fun _ => ⌊a * (u i : ℝ)⌋₊) univ)
    (hB : 0 < B) (hε : 0 < ε)
    (hf : ∀ j, ∀ᶠ i in atTop, Local ⌊a * (u i : ℝ)⌋₊ (W j i) ∧
      prediction (W j i) ⌊a * (u i : ℝ)⌋₊ ≤ B)
    {Y : I → Bond.Test} (hy : ∀ j, Approx ν hS p u hu a (W j) ε (Y j)) :
    ∀ᶠ i in atTop, |scoreAt ν z W i -
      scoreAt ν z (fun j => shade ν hS p u hu (Y j)) i| ≤ replacementCost I C B ε := by
  filter_upwards [hz,eventually_all.mpr hf,eventually_all.mpr hy,
    (floor_large ht ha).eventually (eventually_ge_atTop 2)] with i hi hj hk hr
  exact replace hν hC (hc _ hr) hi (fun j => (hj j).1) (fun j => (hk j).1) hB hε
    (fun j => (hj j).2) (fun j => (hk j).2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior
end
