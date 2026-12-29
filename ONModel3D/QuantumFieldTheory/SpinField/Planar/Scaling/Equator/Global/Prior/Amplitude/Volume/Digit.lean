module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Angle.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Record
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cells of angles with the same leading digits

Equal digits up to a fixed depth put the angular coordinates into one
dyadic interval. The spins then differ by a power of two in the depth.
The probability of a digit pattern is an integral of the marginal density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Volume

open Filter MeasureTheory
open scoped Topology

open StatisticalMechanics PhaseDiagram UniqueCFT.Entropy
open Plane (layer place word measurable_word data sample digit coordinate block mem_block)
open Plane.Angle (bin bit parent unit recover)

theorem bin_eq {x y : ℝ} (hx : x ∈ Set.Ico (0:ℝ) 1) (hy : y ∈ Set.Ico (0:ℝ) 1) {k : ℕ}
    (h : ∀ j < k, bit j x = bit j y) : bin k x = bin k y := by
  induction k with
  | zero =>
    have hz {z : ℝ} (hz : z ∈ Set.Ico (0:ℝ) 1) : bin 0 z = 0 := by
      rw [bin,pow_zero,one_mul]
      exact Nat.floor_eq_zero.mpr hz.2
    rw [hz hx,hz hy]
  | succ k ih =>
    have h₁ := ih fun j hj => h j (hj.trans k.lt_succ_self)
    have e₁ := parent k x
    have e₂ := parent k y
    have h₂ := h k k.lt_succ_self
    rw [bit,bit,decide_eq_decide] at h₂
    omega

theorem coordinate_close {u v : Spin 2} {k : ℕ} (h : ∀ j < k, digit j u = digit j v) :
    ‖u.val - v.val‖ ≤ 2*Real.pi*(1/2:ℝ)^k := by
  have hb := bin_eq (unit u) (unit v) h
  have hp : (0:ℝ) < 2^k := by positivity
  have h₁ := Nat.floor_le (mul_nonneg hp.le (unit u).1)
  have h₂ := Nat.lt_floor_add_one ((2:ℝ)^k * coordinate u)
  have h₃ := Nat.floor_le (mul_nonneg hp.le (unit v).1)
  have h₄ := Nat.lt_floor_add_one ((2:ℝ)^k * coordinate v)
  rw [bin,bin] at hb
  rw [hb] at h₁ h₂
  have ha : |coordinate u - coordinate v| ≤ (1/2:ℝ)^k := by
    have he : |coordinate u - coordinate v| * 2^k =
        |2^k * coordinate u - 2^k * coordinate v| := by
      rw [← mul_sub,abs_mul,abs_of_pos hp,mul_comm]
    rw [one_div_pow,le_div_iff₀ hp,he]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [← XY.complexCoord.norm_map,map_sub]
  change ‖(XY.point u:ℂ) - XY.point v‖ ≤ _
  have he : XY.point u = Circle.exp (-(2*Real.pi*(coordinate u - coordinate v))) * XY.point v := by
    rw [← recover u,← recover v,← Circle.exp_add]
    exact congrArg Circle.exp (by ring)
  rw [he,Circle.coe_mul,← sub_one_mul,norm_mul,Circle.norm_coe,mul_one,Circle.coe_exp,
    mul_comm (↑(-(2*Real.pi*(coordinate u - coordinate v)) : ℝ) : ℂ)]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs,abs_neg,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  exact mul_le_mul_of_nonneg_left ha (by positivity)

variable {n k : ℕ} {A : Finset Sweep.Site} {σ τ : Config}

/-- The first `k` digits of every angle on `A`. -/
def cell (k : ℕ) (A : Finset Sweep.Site) (σ : Config) : UniqueCFT.Entropy.Pattern (block k A) :=
  readPattern (block k A) (word σ)

theorem cell_iff {i : UniqueCFT.Entropy.Pattern (block k A)} :
    cell k A σ = i ↔ word σ ∈ cylinder i := Iff.rfl

theorem measurable_cell (k : ℕ) (A : Finset Sweep.Site) : Measurable (cell k A) :=
  Measurable.of_eval fun i => (measurable_pi_apply (i : Plane.Bit)).comp measurable_word

theorem cell_depends (h : ∀ x ∈ flat A, σ x = τ x) : cell k A σ = cell k A τ := by
  funext i
  exact congrArg (digit i.val.2) (h _ (mem_flat.mpr (mem_block.mp i.property).1))

/-- Width of a cell of depth `k`. -/
def width (k : ℕ) : ℝ := 2*Real.pi*(1/2:ℝ)^k

theorem width_nonneg (k : ℕ) : 0 ≤ width k := by unfold width; positivity

theorem cell_close (h : cell k A σ = cell k A τ) : Close (width k) (flat A) σ τ := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  exact coordinate_close fun j hj => congrFun h ⟨(a,j),mem_block.mpr ⟨ha,hj⟩⟩

/-- Probability of an event of digits on sites inside the cube. -/
theorem data_real {S : Finset Site} (hs : S ⊆ box n) {E : Set (Plane.Bit → Bool)}
    (he : MeasurableSet E) (hd : ∀ σ τ : Config, (∀ x ∈ S, σ x = τ x) → (word σ ∈ E ↔ word τ ∈ E)) :
    (data (sample n)).toMeasure.real E = ∫ σ in word ⁻¹' E, (cube n).dens S σ ∂haar := by
  have hm := measurable_word he
  have h₁ : (data (sample n)).toMeasure.real E = (sample n).toMeasure.real (word ⁻¹' E) := by
    rw [data,ProbabilityMeasure.toMeasure_map,measureReal_def,Measure.map_apply measurable_word he]
    rfl
  let G : Set (Pattern 2 S) := (fun η => fillRegion S XY.aligned η) ⁻¹' (word ⁻¹' E)
  have hg : MeasurableSet G := (continuous_fill S _).measurable hm
  have hh : LayerBridge.Exterior.read S ⁻¹' G = word ⁻¹' E := by
    ext σ
    refine hd _ σ fun x hx => ?_
    exact dite_eq_left hx
  have hi := cube_fits hs G hg
  rw [hh] at hi
  have ho : DependsOn ((word ⁻¹' E).indicator fun _ => (1:ℝ)) (S : Set Site) := by
    intro σ τ h
    have := hd σ τ h
    by_cases hx : σ ∈ word ⁻¹' E
    · have hy : τ ∈ word ⁻¹' E := this.mp hx
      rw [Set.indicator_of_mem hx,Set.indicator_of_mem hy]
    have hy : τ ∉ word ⁻¹' E := mt this.mpr hx
    rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem hy]
  have hp (f : Config → ℝ) : (fun σ => f σ * (word ⁻¹' E).indicator (fun _ => (1:ℝ)) σ) =
      (word ⁻¹' E).indicator f := by
    funext σ
    by_cases hx : σ ∈ word ⁻¹' E
    · rw [Set.indicator_of_mem hx,Set.indicator_of_mem hx,mul_one]
    rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem hx,mul_zero]
  have hq := integral_mean_mul_of (f := (cube n).f) (g := (word ⁻¹' E).indicator fun _ => (1:ℝ))
    (by rw [hp]; exact (integrable (cube n).continuous haar).indicator hm) ho
  rw [hp (mean S (cube n).f),hp (cube n).f,integral_indicator hm,integral_indicator hm] at hq
  rw [h₁,hi]
  exact hq.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Volume
end
