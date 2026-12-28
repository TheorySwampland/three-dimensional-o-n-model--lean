module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Price.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Probe.Defect

/-! Uniform bounds for the coefficients of the alternating defects.
The stream and physical radius are fixed while the grid becomes finer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Price

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Mesh Mesh.Chain Posterior
open Mesh.Root (Trim)
open Mesh.Chain.Detector (joint)

variable {I : Type} [Fintype I] {T : Grid.Table (I ⊕ Fin 2)} {u : Test}
    {h a B m D R C : ℝ}

def lineBound (u : Test) : ℝ :=
  |(u.compact_stream.exists_bound_of_continuous u.stream.continuous).choose|

theorem lineBound_nonneg (u : Test) : 0 ≤ lineBound u := abs_nonneg _

theorem cutLine_le (u : Test) (x y : Point 2) :
    |Flux.cutLine u.stream x y| ≤ lineBound u :=
  cut_bound (fun z => ((u.compact_stream.exists_bound_of_continuous
    u.stream.continuous).choose_spec z).trans (le_abs_self _)) (lineBound_nonneg u) x y

def rigidCost (u : Test) (R C : ℝ) := 2412 * C * R ^ 3 + 6 * lineBound u

theorem rigidCost_pos (u : Test) (hR : 1 ≤ R) (hC : 0 < C) : 0 < rigidCost u R C := by
  have hn := lineBound_nonneg u
  unfold rigidCost
  positivity

private theorem probe_zero (t : Chain.Label) : globalProbe 0 t = probe t := by
  simp [globalProbe, Chain.moment]

private theorem cost_le (hR : 1 ≤ R) (t : Chain.Label) : cost R t ≤ R := by
  unfold cost
  split <;> first | exact le_rfl | exact hR

private theorem volume_le (p q r : Chain.Label) :
    |triVolume (probe p) (probe q) (probe r)| ≤ 6 := by
  refine (triple_bound (probe p).1 (probe q).1 (probe r).1).trans ?_
  calc
    _ ≤ (6 : ℝ) * 1 * 1 * 1 := by
      gcongr
      · exact (probe_bound p).1
      · exact (probe_bound q).1
      · exact (probe_bound r).1
    _ = _ := by norm_num

theorem Uniform.gauge (ht : Uniform T u h a B m D R C) (j : I ⊕ Fin 2) :
    Gauge 0 R C (Probe.motion u (T.pos j)) := by
  have hj : ‖T.pos j - 0‖ ≤ R := by rw [sub_zero]; exact ht.positions _
  constructor
  · simpa only [pow_zero, mul_one] using ht.motion.rotation _ hj
  · simpa only [Chain.velocity, Nat.zero_add, pow_one] using ht.motion.translation _ hj

theorem Uniform.vertex (ht : Uniform T u h a B m D R C) (j : I ⊕ Fin 2)
    (p q : Chain.Label) :
    |vertexChain (Probe.motion u) (T.pos j) (probe p) (probe q)| ≤ rigidCost u R C := by
  have hr := ht.radius
  have hc := ht.positive
  have hr' := zero_le_one.trans hr
  have hz : ‖(0 : Point 2) - 0‖ ≤ R := by simpa using hr'
  have hj : ‖T.pos j - 0‖ ≤ R := by rw [sub_zero]; exact ht.positions _
  have hv := (ht.gauge j).first_bound hj hz hz p q
  simp only [probe_zero] at hv
  have hp := cost_nonneg hr' p
  have hq := cost_nonneg hr' q
  refine hv.trans ?_
  unfold rigidCost
  refine le_trans ?_ (le_add_of_nonneg_right
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) (lineBound_nonneg u)))
  calc
    _ ≤ 2412 * C * R * R := by
      gcongr <;> first | exact cost_le hr _ | norm_num
    _ = 2412 * C * R ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by decide)) (by positivity)

theorem Uniform.edge (ht : Uniform T u h a B m D R C) (j k : I ⊕ Fin 2)
    (p q r : Chain.Label) :
    |edgeChain (Probe.motion u) (Flux.cutLine u.stream) (T.pos j) (T.pos k)
      (probe p) (probe q) (probe r)| ≤ rigidCost u R C := by
  have hr := ht.radius
  have hc := ht.positive
  have hr' := zero_le_one.trans hr
  have hz : ‖(0 : Point 2) - 0‖ ≤ R := by simpa using hr'
  have hj (i) : ‖T.pos i - 0‖ ≤ R := by rw [sub_zero]; exact ht.positions _
  have hg : Gauge 0 R C (meanPair (Probe.motion u) (T.pos j) (T.pos k)) :=
    (((ht.gauge j).add (ht.gauge k)).smul (1 / 2)).mono hr'
      (by rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]; linarith)
  have he := hg.second_bound (hj j) (hj k) hz hz hz p q r
  simp only [probe_zero] at he
  have hp := cost_nonneg hr' p
  have hq := cost_nonneg hr' q
  have hs := cost_nonneg hr' r
  unfold edgeChain rigidCost
  refine (abs_sub _ _).trans (add_le_add (he.trans ?_) ?_)
  · calc
      _ ≤ 2412 * C * R * R * R := by
        gcongr
        · exact cost_le hr p
        · exact cost_le hr q
        · exact cost_le hr r
      _ = _ := by ring
  rw [abs_mul, mul_comm 6]
  exact mul_le_mul (cutLine_le _ _ _) (volume_le p q r) (abs_nonneg _) (lineBound_nonneg u)

theorem Uniform.rigid {ν : Grid.Law} {E : ℝ}
    (ht : Uniform T u h a B m D R C) (hE : 0 ≤ E)
    (hv : ∀ j, T.pos j ∈ Support.active u →
      MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure (Probe.vertexTerm ν T u m j)
        (36 * rigidCost u R C * E))
    (he : ∀ j k, j ≠ k → T.pos j ∈ Support.active u ∨ T.pos k ∈ Support.active u →
      MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure (Probe.edgeTerm ν T u m j k)
        (216 * rigidCost u R C * E)) :
    MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure (Probe.rigidTest ν T u m)
      (144 * D ^ 2 * rigidCost u R C * E) := by
  have hc := rigidCost_pos u ht.radius ht.positive
  have hd := (card_le_dimension _).trans ht.dimension
  have hD := (Grid.one_le_dimension _).trans ht.dimension
  have hp := hd.trans (show D ≤ D ^ 2 by nlinarith)
  have hq := pow_le_pow_left₀ (Nat.cast_nonneg _) hd 2
  refine (Probe.rigid_of_uniform (by positivity) (by positivity) hv he).mono ?_
  refine (add_le_add
    (mul_le_mul_of_nonneg_right hp (by positivity))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hq (by positivity)) zero_le_two)).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Price
end
