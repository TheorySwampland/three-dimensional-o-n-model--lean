module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Experiment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Margin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Directional

/-! The velocity of every stress is read at its original physical
site. All finite lists are indexed in insertion order, so no
permutation choices occur in the directional sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Experiment

open Filter QFTInfra.Foundation QFTInfra.CFT
open scoped Topology
open Delete.Exterior.Shell (base)

variable {ι : Type*} {l : Filter ι} {Z : Experiment ι}
    {A B C : ℝ} {p d : ℕ} {s : Marks} {t : ℝ}

def site (Z : Experiment ι) (s : Marks) (t : ℝ) :=
  join (travel Z.origin Z.unit t 0) Z.fixed
    (fun k : Fin s.length => travel Z.origin Z.unit t (s.get k).1)

def velocity (s : Marks) :=
  join (axis (d := 2) 2) (0 : Point 2)
    (fun k : Fin s.length => (1-base (s.get k).1) • axis (d := 2) 2)

abbrev axes (s : Marks) : Fin ((s.length+2)*3) ≃ Fin (s.length+2) × Fin 3 :=
  finProdFinEquiv.symm

def speed (s : Marks) (b : Fin ((s.length+2)*3)) :=
  velocity s (axes s b).1 (axes s b).2

def difference (Z : Experiment ι) (s : Marks) (t : ℝ) :=
  Walk.differences (axes s) Z.N (Z.centers s t) Z.W (Z.letters s) (speed s)

theorem velocity_eq (Z : Experiment ι) (s : Marks) (t u : ℝ)
    (k : Fin (s.length+2)) (j : Fin 3) :
    Z.site s u k j - Z.site s t k j = (u-t)*speed s ((axes s).symm (k,j)) := by
  rw [speed,Equiv.apply_symm_apply]
  cases k using Fin.cases with
  | zero =>
    simp only [site,velocity,join,Fin.cons_zero,Parallel.origin,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul]
    ring
  | succ k =>
    cases k using Fin.cases with
    | zero => simp [site,velocity,join]
    | succ k =>
      simp only [site,velocity,join,Fin.cons_succ,travel,Pi.add_apply,
        Pi.smul_apply,smul_eq_mul]
      ring

theorem Fits.placed (h : Z.Fits l p d A B C) (s : Marks) (t : ℝ) (k : Fin (s.length+2)) :
    Tendsto (fun i => scale (Z.N i) (Z.centers s t i k)) l (𝓝 (Z.site s t k)) := by
  cases k using Fin.cases with
  | zero => exact h.moving t
  | succ k =>
    cases k using Fin.cases with
    | zero => exact h.still
    | succ k =>
      simp only [centers,Parallel.positions,join,Fin.cons_succ,site]
      exact scale_grid h.grows _

theorem Fits.speed (h : Z.Fits l p d A B C) (s : Marks) (t u : ℝ)
    (k : Fin (s.length+2)) (j : Fin 3) :
    Tendsto (fun i => (Z.centers s u i k j:ℝ)/Z.N i - (Z.centers s t i k j:ℝ)/Z.N i)
      l (𝓝 ((u-t)*Experiment.speed s ((axes s).symm (k,j)))) := by
  rw [← velocity_eq Z]
  exact (tendsto_pi_nhds.mp (h.placed s u k) j).sub
    (tendsto_pi_nhds.mp (h.placed s t k) j)

theorem Fits.priced (h : Z.Fits l p d A B C) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (s : Marks) (k : Fin (s.length+2)) : Walk.Priced l Z.N (fun i => Z.letters s i k) := by
  cases k using Fin.cases with
  | zero => exact ⟨p,A,hA,h.near⟩
  | succ k =>
    cases k using Fin.cases with
    | zero => exact ⟨d,B,hB,h.far⟩
    | succ k =>
      simp only [letters,probes,join,Fin.cons_succ]
      exact ⟨3,C,hC,h.stress _⟩

theorem Fits.clear (h : Z.Fits l p d A B C) (hd : Distinct s) (hi : Within shell s)
    (ht : |t| ≤ Z.unit) (hl : ∀ y z, Z.unit/2 * dist y z ≤
      dist (travel Z.origin Z.unit t y) (travel Z.origin Z.unit t z)) :
    ∃ δ > (0:ℝ), δ ≤ 1 ∧ ∀ᶠ i in l, Walk.Clear (Z.N i) δ (Z.W i) (Z.centers s t i) :=
  margin (e := order s hd) h.grows h.positive h.small ht hi h.gap hl h.away (h.positions hd t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Experiment
end
