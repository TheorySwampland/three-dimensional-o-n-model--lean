module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Margin.Size
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Volume.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Profile.Result

/-! Rescaled windows on the lattice. A leg carries the axial normalisation of the magnetic field, a mark the amplitude of the second harmonic, and both carry the inverse volume. Only a bound and a bounded support are used at this stage. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice

open MeasureTheory Filter Threshold QFTInfra.Foundation
open Harmonic.Spatial (point)
open Qualification (amplitude amplitude_pos)
open Relative.Probe (frame)
open Prediction (observedSites mem_observedSites)
open Long.Profile (Selected)
open scoped Topology ENNReal
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Λ : Finset Site} {η M : ℝ}
  {v j L : ℕ} {a b ψ : Point 2 → ℝ} {x y : Site}

/-- A nonnegative profile with an upper bound and support in a fixed cube. -/
structure Bump (a : Point 2 → ℝ) (M : ℝ) (L : ℕ) : Prop where
  nonneg : 0 ≤ a
  upper : ∀ X, a X ≤ M
  support : ∀ X, a X ≠ 0 → ‖X‖ ≤ L

def legUnit (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ) :=
  ((2:ℝ)^v)^3 * Real.sqrt (axial ν (2^v))
def markUnit (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ) :=
  ((2:ℝ)^v)^3 * amplitude ν (2^v)
def leg (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ) (a : Point 2 → ℝ) (x : Site) :=
  a (point v x) / legUnit ν v
def mark (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ) (ψ : Point 2 → ℝ) (x : Site) :=
  ψ (point v x) / markUnit ν v
def inside (Λ : Finset Site) (f : Site → ℝ) (x : ↥Λ) := f x.val

theorem axial_pos (hν : IsFreeBoundaryState betaChi ν) (r : ℕ) : 0 < axial ν r :=
  Harmonic.Pair.ref_pos hν .magnetic r

theorem legUnit_pos (hν : IsFreeBoundaryState betaChi ν) (v : ℕ) : 0 < legUnit ν v :=
  mul_pos (by positivity) (Real.sqrt_pos.mpr (axial_pos hν _))

theorem markUnit_pos (hν : IsFreeBoundaryState betaChi ν) (v : ℕ) : 0 < markUnit ν v :=
  mul_pos (by positivity) (amplitude_pos hν _)

theorem legUnit_sq (hν : IsFreeBoundaryState betaChi ν) (v : ℕ) :
    legUnit ν v^2 = ((2:ℝ)^v)^6 * axial ν (2^v) := by
  rw [legUnit,mul_pow,Real.sq_sqrt (axial_pos hν _).le]
  ring

theorem Bump.scale_nonneg (h : Bump a M L) : 0 ≤ M := (h.nonneg 0).trans (h.upper 0)

theorem Bump.add {M' : ℝ} (h : Bump a M L) (h' : Bump b M' L) : Bump (a+b) (M+M') L :=
  ⟨add_nonneg h.nonneg h'.nonneg,fun X => add_le_add (h.upper X) (h'.upper X),fun X hX => by
    by_cases ha : a X = 0
    · exact h'.support X fun hb => hX (by rw [Pi.add_apply,ha,hb,add_zero])
    · exact h.support X ha⟩

theorem Bump.enlarge {K : ℕ} {M' : ℝ} (h : Bump a M L) (hM : M ≤ M') (hL : L ≤ K) : Bump a M' K :=
  ⟨h.nonneg,fun X => (h.upper X).trans hM,fun X hX => (h.support X hX).trans (Nat.cast_le.mpr hL)⟩

theorem Bump.sum {P : Type*} (s : Finset P) {a : P → Point 2 → ℝ} {M : P → ℝ}
    (h : ∀ p ∈ s, Bump (a p) (M p) L) : Bump (∑ p ∈ s, a p) (∑ p ∈ s, M p) L := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨le_rfl,fun _ => le_rfl,fun _ hX => (hX rfl).elim⟩
  | insert p s hp ih =>
    rw [Finset.sum_insert hp,Finset.sum_insert hp]
    exact (h p (Finset.mem_insert_self ..)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Restriction to a set keeps the bounds. -/
theorem Bump.restrict (h : Bump a M L) (E : Set (Point 2)) : Bump (E.indicator a) M L :=
  ⟨Set.indicator_nonneg fun X _ => h.nonneg X,fun X => (Set.indicator_le_self' (fun _ _ => h.nonneg X) X).trans
    (h.upper X),fun X hX => h.support X fun ha => hX (by
      by_cases hE : X ∈ E
      · rw [Set.indicator_of_mem hE,ha]
      · exact Set.indicator_of_notMem hE _)⟩

/-- Sites where a rescaled profile is nonzero lie in the fixed enclosing frame. -/
theorem Bump.in_frame (h : Bump a M L) (hL : L ≤ 2^j) (hx : a (point v x) ≠ 0) :
    x ∈ frame 0 (v+j) := by
  have hn := h.support _ hx
  rw [Harmonic.Volume.snap_norm,div_le_iff₀ (by positivity)] at hn
  have hl : (L:ℝ)*2^v ≤ ((2^(v+j):ℕ):ℝ) := by
    rw [Nat.cast_pow,Nat.cast_two,pow_add,mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hL) (by positivity)
  refine Relative.Probe.frame_mem.mpr fun i => ?_
  have hi : |(x i:ℝ)| ≤ ((2^(v+j):ℕ):ℝ) := (norm_le_pi_norm x i |>.trans' (by simp [Int.norm_eq_abs])).trans
    (hn.trans hl)
  have hz : |x i| ≤ ((2^(v+j):ℕ):ℤ) := by exact_mod_cast hi
  have hp : (0:ℤ) < ((2^(v+j):ℕ):ℤ) := by positivity
  rw [Pi.zero_apply,sub_zero,Nat.cast_mul,Nat.cast_ofNat]
  obtain ⟨h₁,h₂⟩ := abs_le.mp hz
  constructor <;> omega

theorem leg_nonneg (hν : IsFreeBoundaryState betaChi ν) (h : Bump a M L) : 0 ≤ leg ν v a :=
  fun _ => div_nonneg (h.nonneg _) (legUnit_pos hν v).le

theorem mark_nonneg (hν : IsFreeBoundaryState betaChi ν) (h : Bump ψ M L) : 0 ≤ mark ν v ψ :=
  fun _ => div_nonneg (h.nonneg _) (markUnit_pos hν v).le

/-- A rescaled profile is below its height on the indicator of the frame. -/
theorem below_flat {U : ℝ} (h : Bump a M L) (hL : L ≤ 2^j) (hU : 0 < U) :
    inside Λ (fun x => a (point v x)/U) ≤ (M/U) • flat (observedSites Λ (frame 0 (v+j))) := by
  intro x
  rw [Pi.smul_apply,flat,inside,smul_eq_mul]
  by_cases hx : a (point v x.val) = 0
  · rw [hx,zero_div]
    exact mul_nonneg (div_nonneg h.scale_nonneg hU.le) (by split <;> norm_num)
  · rw [ite_eq_left ((mem_observedSites ..).mpr (h.in_frame hL hx)),mul_one]
    exact div_le_div_of_nonneg_right (h.upper _) hU.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
end
