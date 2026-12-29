module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Gradient

/-! At zero gradient each positive coefficient of the actual limiting
posterior is zero. The finite unperturbed reading is exact at every
radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion

open Reference Reference.LocalTest MeasureTheory Filter Finset
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {r : ℕ} {K : Channel (width r) A} {hk : K.push q = q}
    {e : Estimates hk} {n j k N : ℕ}

open Recovery.Layer.Band.Tree (combine)
open Restart.Layer (potential potential_zero)

variable {ι : Type*} {h : Row ι hk}

open Restart.Layer (gradient)
open MvPowerSeries

variable [DecidableEq ι] {d : ι →₀ ℕ}

theorem zero_entry (e : Estimates hk) (n : ℕ) (hd : d ≠ 0) :
    (finiteWeights e (0 : Row ι hk) rfl n).entry d = 0 := by
  let w := finiteWeights e (0 : Row ι hk) rfl n
  have hw : w = boltzmann (ι := ι) e 0 rfl :=
    boltzmann_eq e (funext fun _ => potential_zero hk n)
  have ho : multiply (w.entry d) = 0 := by
    change coeff d w.operator = 0
    rw [hw,boltzmann_zero,coeff_one,ite_eq_right hd]
  let z : regular hk := ⟨_,regular_one e⟩
  exact ((LinearMap.congr_fun (multiply_one e) (w.entry d)).symm.trans
    (times_comm z (w.entry d))).trans (LinearMap.congr_fun ho z)

theorem zero_read (e : Estimates hk) (n : ℕ) (S : Finset Site) (f : regular hk)
    (hd : d ≠ 0) :
    read (finiteWeights e (0 : Row ι hk) rfl n) S f d = 0 := by
  have ht (x : regular hk) : times 0 x = 0 := (times_comm _ _).trans (map_zero (multiply x))
  rw [recursion,zero_entry e n hd,ht,map_zero,sum_eq_zero,sub_zero]
  intro x hx
  obtain ⟨ha,hb⟩ := earlier_mem hx
  have hf : x.1 ≠ 0 := fun he => hb.ne (by rwa [he,zero_add] at ha)
  rw [zero_entry e n hf,map_zero,ht]

theorem Screen.flat (he : Screen e) (hh : Homogeneous q) {h₀ : h 0 = 0}
    (hz : ∀ d, gradient hh e 0 (h d) = 0)
    {T : (ι →₀ ℕ) → Module.End ℝ (regular hk)}
    (hT : Approaches (finiteWeights e h h₀) cubes.box T) (hd : d ≠ 0) :
    T d = 0 := by
  obtain ⟨V,hV,_⟩ := he.approaches hh (h := (0 : Row ι hk)) rfl
  have hv (a) : gradient hh e 0 (h a - (0 : Row ι hk) a) = 0 := by
    rw [Pi.zero_apply,sub_zero,hz]
  rw [← he.gradient_eq hh hv hV hT]
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  refine tendsto_nhds_unique (hV d f) ?_
  change Tendsto (fun n => (read (finiteWeights e (0 : Row ι hk) rfl n)
    (cubes.box n) f d).val) atTop (𝓝 _)
  simp only [zero_read _ _ _ _ hd]
  exact tendsto_const_nhds

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion
