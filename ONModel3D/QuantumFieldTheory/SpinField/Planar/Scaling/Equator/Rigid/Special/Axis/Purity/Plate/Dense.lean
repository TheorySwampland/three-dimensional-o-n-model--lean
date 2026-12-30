module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Plate.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Preparation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Physical vectors realized by bounded spin functions in slabs of physical
height c and width q. A quantum reading inside the width followed by positive
heat keeps this class, with an arbitrarily small loss in both sizes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Plate

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Ultra
open Equator.Loop.Time.Light.Plane
open Equator.Plane (block_mono layer)
open Equator.Plane.Bridge (Config)
open scoped Topology

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) {t : ℕ → ℝ} (ht : Tendsto t U atTop)

/-- The number of lattice sites in the physical length c. -/
def size (t : ℕ → ℝ) (c : ℝ) (i : ℕ) : ℕ := ⌊c * Real.exp (t i)⌋₊

/-- Vectors read in slabs of physical height c and width q. -/
def Slab (c q : ℝ) (z : Hilbert hν (nested_le U hW) ht) : Prop :=
  ∃ ξ : sections (family ν), vector U ξ = toWhole hν hW ht z ∧
    ∀ᶠ i in U, Reads ν (size t c i) (size t q i) (ξ.val i)

variable {hν hW ht} {c q c' q' : ℝ} {z w : Hilbert hν (nested_le U hW) ht}

theorem size_mono (h : c ≤ c') (i : ℕ) : size t c i ≤ size t c' i :=
  Nat.floor_mono (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)

theorem Slab.mono (h : Slab hν hW ht c q z) (hc : c ≤ c') (hq : q ≤ q') : Slab hν hW ht c' q' z := by
  obtain ⟨ξ,he,h⟩ := h
  exact ⟨ξ,he,h.mono fun i hi => hi.mono (size_mono hc i) (size_mono hq i)⟩

theorem slab_origin : Slab hν hW ht c q (origin hν (nested_le U hW) ht) :=
  ⟨Plane.vacuum ν,(toWhole_origin hν hW ht).symm,.of_forall fun _ => reads_vacuum _ _⟩

theorem Slab.add (h : Slab hν hW ht c q z) (h' : Slab hν hW ht c q w) :
    Slab hν hW ht c q (z+w) := by
  obtain ⟨ξ,he,h⟩ := h
  obtain ⟨η,he',h'⟩ := h'
  refine ⟨ξ+η,by rw [map_add,map_add,he,he'],?_⟩
  filter_upwards [h,h'] with i hi hi'
  exact hi.add hi'

theorem Slab.smul (a : ℂ) (h : Slab hν hW ht c q z) : Slab hν hW ht c q (a • z) := by
  obtain ⟨ξ,he,h⟩ := h
  exact ⟨a • ξ,by rw [map_smul,map_smul,he],h.mono fun i hi => hi.smul a⟩

/-- The steps for the time s fit into the lattice height left by c. -/
theorem size_count {s : ℝ} (hs : 0 < s) (hc : 0 ≤ c) (h : c+s < c') (ht : Tendsto t U atTop) :
    ∀ᶠ i in U, size t c i + 1 + 2*count t s i ≤ size t c' i := by
  have he := Real.tendsto_exp_atTop.comp ht
  filter_upwards [he.eventually_ge_atTop ((c'-c-s)⁻¹)] with i hi
  have hE := Real.exp_pos (t i)
  have h₁ : 1 ≤ (c'-c-s) * Real.exp (t i) := by
    have hp : 0 < c'-c-s := by linarith only [h]
    have := mul_le_mul_of_nonneg_left hi hp.le
    rwa [mul_inv_cancel₀ hp.ne'] at this
  have h₂ : (size t c i:ℝ) ≤ c * Real.exp (t i) := Nat.floor_le (by positivity)
  have h₃ : (count t s i:ℝ) ≤ Real.exp (t i) / 2 * s := Nat.floor_le (by positivity)
  refine Nat.le_floor ?_
  push_cast
  linarith only [h₁,h₂,h₃]

/-- Heat after a reading inside the width q. -/
theorem Slab.insert {s : ℝ} (hs : 0 < s) (hc : 0 ≤ c) (hq : 0 ≤ q) (hc' : c+s < c') (hq' : q < q')
    {P : Patch} {X : operators Wave.Layer}
    (hP : ∀ᶠ p : Index in nested U W, ∀ x ∈ P p.1 p.2.1, ∀ j : Fin 2,
      |(x j : ℝ)| ≤ q * Real.exp (t p.1))
    (hf : Framed (nested U W) t P) (hX : Wave.On (nested U W) P X) (h : Slab hν hW ht c q z) :
    Slab hν hW ht c' q' (time hν (nested_le U hW) ht ((s:ℂ)*Complex.I)
      (observe hν (nested_le U hW) ht X z)) := by
  classical
  obtain ⟨ξ,he,h⟩ := h
  obtain ⟨C,hC⟩ := X.property
  have hK (p : Index) : ‖X.val p‖ ≤ max C 0 := (hC p).trans (le_max_left _ _)
  let B (i : ℕ) := layer (size t q i)
  let Q : Patch := fun i _ => B i
  have hsub : ∀ᶠ p : Index in nested U W, P.bits p ⊆ Q.bits p := by
    filter_upwards [hP] with p hp
    refine block_mono le_rfl fun x hx => ?_
    change x ∈ layer (size t q p.1)
    rw [layer,Fintype.mem_piFinset]
    intro j
    have hj := abs_le.mp (hp x hx j)
    have h0 : 0 ≤ q * Real.exp (t p.1) := mul_nonneg hq (Real.exp_pos _).le
    refine Finset.mem_Icc.mpr ?_
    rw [size,Int.natCast_floor_eq_floor h0]
    have hl : -(x j) ≤ ⌊q * Real.exp (t p.1)⌋ :=
      Int.le_floor.mpr (by simpa only [Int.cast_neg] using neg_le.mp hj.1)
    exact ⟨neg_le.mp hl,Int.le_floor.mpr hj.2⟩
  have hfit : ∀ᶠ p : Index in nested U W, Q.bits p ⊆ Patch.total p := by
    refine eventually_nested.mpr (.of_forall fun i =>
      Eventually.filter_mono hW (eventually_curry_iff.mpr ?_))
    filter_upwards [Equator.Plane.Limit.eventually_layer (B i)] with n hn
    exact .of_forall fun _ => block_mono le_rfl hn
  have hrow : ∀ᶠ i in U, rowOn W X i (B i) := eventually_nested.mp (hX.mono hsub hfit)
  have hex (i : ℕ) : ∃ T : Whole ν →L[ℂ] Whole ν, Edge.Fixed hν (B i) (max C 0) T ∧
      (rowOn W X i (B i) → ‖step hν (T (ξ.val i)) -
        step hν (Edge.rowWeak ν W i X (ξ.val i))‖ < Real.exp (-(t i))) := by
    by_cases hi : rowOn W X i (B i)
    · obtain ⟨T,hT,hd⟩ := Edge.fixed_after_step hν hW hi hK (ξ.val i) (Real.exp_pos (-(t i)))
      exact ⟨T,hT,fun _ => hd⟩
    · exact ⟨0,Edge.fixed_zero hν (B i) (le_max_right _ _),fun h => absurd h hi⟩
  choose A hA hA' using hex
  let T : operators (family ν) := ⟨A,max C 0,fun i => Edge.Fixed.bound hν (hA i)⟩
  have hlim : Tendsto (fun i => ‖step hν ((act T ξ).val i) -
      step hν ((act (Edge.genuine ν W X) ξ).val i)‖) U (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (hrow.mono fun i hi => (hA' i hi).le) ?_
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)
  refine ⟨act (wholePower (step hν) (step_norm hν) (count t s)) (act T ξ),?_,?_⟩
  · rw [toWhole_observe_heat hν hW ht hs hf hX,← he,replace_after_step hν ht hs _ _ hlim,
      operator_vector,operator_vector]
  have hone := size_count (c := q) (c' := q') (s := (q'-q)/2) (by linarith only [hq']) hq
    (by linarith only [hq']) ht
  filter_upwards [h,eventually_count ht hs,size_count hs hc hc' ht,hone] with i hi hk hn hq₁
  have hb : ∀ x ∈ B i, |x 0| ≤ (size t q i:ℤ) ∧ |x 1| ≤ (size t q i:ℤ) := by
    intro x hx
    have hx' := Fintype.mem_piFinset.mp hx
    exact ⟨abs_le.mpr (Finset.mem_Icc.mp (hx' 0)),abs_le.mpr (Finset.mem_Icc.mp (hx' 1))⟩
  exact (hi.insert hν (hA i) hb hk).mono hn (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Plate
end
