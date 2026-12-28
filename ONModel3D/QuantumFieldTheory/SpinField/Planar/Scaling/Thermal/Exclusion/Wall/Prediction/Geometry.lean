module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prepare

/-! The radii of the independent prediction boxes are a fixed positive
fraction of physical distance. The original source box keeps its own
radius, independently of the separation between the heat slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction

open Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Thermal.Dose.Forest (thermal continuous_thermal)
open Stress.Fixed (IsBoundedObservable prediction)

variable {B K n r k : ℕ} {p : Pair} {δ M : ℝ} {x : Fin k → LatticeBond}

/-- The observed near wall has the layer just beyond the strict interior. -/
def front (B K n : ℕ) := small B K n + 1

def width (B K : ℕ) (δ : ℝ) := min (δ / 16) (Ring.width B K / 16)

theorem width_pos (hB : 8 < B) (hK : 256 ≤ K) (hδ : 0 < δ) : 0 < width B K δ := by
  have := Ring.width_pos hB hK
  unfold width
  positivity

theorem front_local (h : Geometry p B K n) (hm : prediction p.X (front B K n) ≤ M) :
    Local p.X (front B K n) M := by
  refine ⟨IsBoundedObservable.of_continuous p.X.continuous, p.near.mono ?_, hm⟩
  rw [h.near]
  exact Finset.coe_subset.mpr (Critical.Cut.box_subset (Nat.le_succ _))

theorem front_bound (h : Geometry p B K n) :
    4 * (front B K n : ℝ) ≤ (Ring.radius B K n : ℝ) := by
  have hb := h.collar
  have hi := Ring.inner_pos hb h.size
  have hB : (1 : ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
  rw [front, small, Nat.sub_add_cancel h.steps]
  have he : 4 * (Ring.inner B K / (4 * B : ℝ) * n) = Ring.inner B K * n / B := by ring
  have hf := Nat.floor_le (by positivity : 0 ≤ Ring.inner B K / (4 * B : ℝ) * n)
  have hl := div_le_self (by positivity : 0 ≤ Ring.inner B K * n) hB
  linarith only [hf, he, hl, h.fits.inside, mul_nonneg hi.le (Nat.cast_nonneg (α := ℝ) n)]

theorem cubes (h : Geometry p B K n) (hr : 0 < r)
    (hsmall : (r : ℝ) ≤ width B K δ * n)
    (hx : ∀ j, x j ∈ bonds B K n) (ha : ¬ near δ n x) :
    Cubes (front B K n) (fun j => (x j).1) (fun _ => r) := by
  have hp : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h₁ := hsmall.trans (mul_le_mul_of_nonneg_right
    (min_le_left (δ/16) (Ring.width B K/16)) (Nat.cast_nonneg _))
  have h₂ := hsmall.trans (mul_le_mul_of_nonneg_right
    (min_le_right (δ/16) (Ring.width B K/16)) (Nat.cast_nonneg _))
  refine ⟨Nat.succ_pos _, fun _ => hr, fun i => ?_, fun i j hij => ?_⟩
  · have ho := (Ring.Lattice.mem_band.mp (XY.Current.mem_internal.mp (hx i)).1).1
    have hu : Ring.width B K * n < (Ring.radius B K n : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    linarith only [front_bound h, ho, hu, h₂, hp]
  · have ht : δ * n < Thermal.Dose.Forest.gap (x i) (x j) :=
      lt_of_not_ge fun hh => ha ⟨i,j,hij,hh⟩
    rw [Thermal.Dose.Forest.gap, ← dist_eq_norm] at ht
    linarith only [hp, h₁, ht]

/-- One centered thermal bond in each of the three lattice directions. -/
def bond (T : ℕ → ℝ) (n : ℕ) (j : Fin 3) : Probe :=
  thermal (XY.freeState betaChi) T 1 n (0,j)

theorem bond_local (T : ℕ → ℝ) (n : ℕ) (j : Fin 3) (hr : 0 < r)
    (hm : prediction (bond T n j) r ≤ M) : Local (bond T n j) r M := by
  refine ⟨IsBoundedObservable.of_continuous (continuous_thermal ..), ?_, hm⟩
  intro σ τ he
  have h₀ : (0 : Site) ∈ box r := Critical.mem_box_norm.mpr (by simp)
  have h₁ : target (0,j) ∈ box r := by
    rw [← Nat.sub_add_cancel hr]
    exact (Pressure.step_mem_box_succ (Critical.mem_box_norm.mpr (by simp)) j).1
  simp only [bond, thermal, bondValue_apply, he _ h₀, he _ h₁]

theorem bond_translate (h : Ring.Fits B K n) (T : ℕ → ℝ) {e : LatticeBond}
    (he : e ∈ bonds B K n) (σ : SpinConfiguration 2) :
    bond T n e.2 (QFTInfra.Lattice.MaximalCorrelation.translate e.1 σ) =
      thermal (XY.freeState betaChi) T 1 n e σ := by
  have ht := (NonGaussian.Threshold.state_of_free
    (XY.freeState_free NonGaussian.Threshold.betaChi_pos.le)).stationary
  have h₀ : (0,e.2) ∈ incidentBonds (box (1*n)) :=
    mem_incident.mpr (.inl (Critical.mem_box_norm.mpr (by simp)))
  have hx : e ∈ incidentBonds (box (1*n)) := by
    rw [one_mul]
    exact mem_incident.mpr (.inl (Slot.inside h he))
  simp only [bond, thermal, ite_eq_left h₀, ite_eq_left hx, readings_bondValue ht,
    bondValue_apply, QFTInfra.Lattice.MaximalCorrelation.translate, target, zero_add, add_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction
