module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Ratio

/-! A local finite potential keeps its precise support in the formal exponential.
Every coefficient of a normalized report is still a test on the observed box. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion

open Reference Reference.LocalTest MeasureTheory Filter Finset
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open Restart.Layer StatisticalMechanics
open Stress.Fixed.Construction.Mesh.Root.Block (width)

theorem crop_supported (hk : K.push q = q) (s : ℕ) (f : regular hk) :
    Supported (box s) (crop hk s f) :=
  (source hk).localize_large (show box s ⊆ box s from le_rfl) f.val

section

variable {m : ℕ} {L : Channel (width m) A} (hk : L.push q = q)

theorem sumAt_supported {V W : Finset Site} {s : ℕ} (f : regular hk)
    (h : ∀ u ∈ V, ∀ j ≤ s, move u (box j) ⊆ W) :
    Supported W (sumAt hk V s f) := by
  change (source hk).localize W (∑ j ∈ range (s+1), contribution hk V j f) = _
  rw [map_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [contribution,map_sum]
  exact sum_congr rfl fun u hu =>
    (source hk).localize_expand (h u hu j (Nat.le_of_lt_succ (mem_range.mp hj))) _

theorem sumAt_zero (V : Finset Site) (s : ℕ) : sumAt hk V s 0 = 0 := by
  apply Subtype.ext
  simp only [sumAt,contribution_zero,sum_const_zero,Submodule.coe_zero]

theorem sumAt_add {V W : Finset Site} (h : W ⊆ V) (s : ℕ) (f : regular hk) :
    sumAt hk V s f = sumAt hk (V \ W) s f + sumAt hk W s f := by
  apply Subtype.ext
  simp only [sumAt,Submodule.coe_add,← sum_add_distrib]
  exact sum_congr rfl fun j _ => (sum_sdiff h).symm

end

variable {ι : Type*} [DecidableEq ι] {e : Estimates hk}

theorem supported_boltzmann (e : Estimates hk) {h : (ι →₀ ℕ) → regular hk}
    (h₀ : h 0 = 0) {V : Finset Site} (hh : ∀ d, Supported V (h d)) (d : ι →₀ ℕ) :
    Supported V ((boltzmann e h h₀).entry d) :=
  boltzmann_induction e (fun _ : Unit => h) (fun _ => h₀) (fun _ u => Supported V (u ()))
    (Supported.one e V) (fun _ => Supported.zero hk V)
    (fun _ _ _ ha hb => ha.add hb) (fun _ _ _ _ ha hb => ha.times hb)
    (fun _ c _ hf => hf.smul c) hh d

theorem supported_read (w : Density ι e) (S : Finset Site) (f : regular hk) (d : ι →₀ ℕ) :
    Supported S (read w S f d) := by
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    rw [recursion]
    exact (Supported.step e S _).sub (Supported.sum (earlier d)
      (fun x => times (finite_step e S (w.entry x.1)) (read w S f x.2))
      (fun x hx => (Supported.step e S _).times (ih x.2 (earlier_mem hx).2)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion
