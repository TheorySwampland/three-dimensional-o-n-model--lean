module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Rigid.Remote

/-! # Bound the alternating coefficients of a jet and an edge potential -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Rigid

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Posterior
open Mesh.Chain (MeanAbs observedTable Jet Potential)
open Mesh.Chain.Detector (joint)
open Mesh.Root (Trim Nets)
open Response.Probe (Sample Bounds normal unitMixed)
open Equator.Trace.Source.Local
open Stress.Fixed.Construction.Response
open Response.Price (centerTV motionSlots dimension_le card_le_dimension Slot slot_probe slot_bracket)

variable {I J : Type} [Fintype I] [Fintype J] {ν : Grid.Law}
    {T : Grid.Table I} {U : Grid.Table J} {e : J ↪ I}
    {b : Spacing} {u : Set (Point 2)} {h a B m D R w E G : ℝ} {n ρ : ℕ}
    {η : Fin ρ ↪ I × Fin 2}

open Mesh.Chain

variable {V : Jet} {H : Potential} {C K F : ℝ}

def rigidCost (R C K : ℝ) := 2412 * C * R ^ 3 + 6 * K

private theorem probe_zero (t : Chain.Label) : globalProbe 0 t = probe t := by
  simp [globalProbe, Chain.moment]

private theorem label_cost_le (hR : 1 ≤ R) (t : Chain.Label) : cost R t ≤ R := by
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

theorem Design.gauge (ht : Design T ν b u η h a B m D R w E G)
    (hl : LocalBound V (edgeFlux H) 0 R C 0) (j : I) :
    Gauge 0 R C (V (T.pos j)) := by
  have hj : ‖T.pos j - 0‖ ≤ R := by rw [sub_zero]; exact ht.positions _
  constructor
  · simpa only [pow_zero, mul_one] using hl.rotation _ hj
  · simpa only [Chain.velocity, Nat.zero_add, pow_one] using hl.translation _ hj

theorem Design.vertex (ht : Design T ν b u η h a B m D R w E G)
    (hc : 0 ≤ C) (hK : 0 ≤ K) (hl : LocalBound V (edgeFlux H) 0 R C 0) (j : I)
    (p q : Chain.Label) :
    |vertexChain V (T.pos j) (probe p) (probe q)| ≤ rigidCost R C K := by
  have hr := ht.radius
  have hr' := zero_le_one.trans hr
  have hz : ‖(0 : Point 2) - 0‖ ≤ R := by simpa using hr'
  have hj : ‖T.pos j - 0‖ ≤ R := by rw [sub_zero]; exact ht.positions _
  have hv := (ht.gauge hl j).first_bound hj hz hz p q
  simp only [probe_zero] at hv
  have hp := cost_nonneg hr' p
  have hq := cost_nonneg hr' q
  refine hv.trans ?_
  unfold rigidCost
  refine le_trans ?_ (le_add_of_nonneg_right
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) hK))
  calc
    _ ≤ 2412 * C * R * R := by
      gcongr <;> first | exact label_cost_le hr _ | norm_num
    _ = 2412 * C * R ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by decide)) (by positivity)

theorem Design.edge (ht : Design T ν b u η h a B m D R w E G)
    (hc : 0 ≤ C) (hK : 0 ≤ K) (hl : LocalBound V (edgeFlux H) 0 R C 0)
    (hk : ∀ j k, |H (T.pos j) (T.pos k)| ≤ K) (j k : I)
    (p q r : Chain.Label) :
    |edgeChain V H (T.pos j) (T.pos k)
      (probe p) (probe q) (probe r)| ≤ rigidCost R C K := by
  have hr := ht.radius
  have hr' := zero_le_one.trans hr
  have hz : ‖(0 : Point 2) - 0‖ ≤ R := by simpa using hr'
  have hj (i) : ‖T.pos i - 0‖ ≤ R := by rw [sub_zero]; exact ht.positions _
  have hg : Gauge 0 R C (meanPair V (T.pos j) (T.pos k)) :=
    (((ht.gauge hl j).add (ht.gauge hl k)).smul (1 / 2)).mono hr'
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
        · exact label_cost_le hr p
        · exact label_cost_le hr q
        · exact label_cost_le hr r
      _ = _ := by ring
  rw [abs_mul, mul_comm 6]
  exact mul_le_mul (hk j k) (volume_le p q r) (abs_nonneg _) hK

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Rigid
end
