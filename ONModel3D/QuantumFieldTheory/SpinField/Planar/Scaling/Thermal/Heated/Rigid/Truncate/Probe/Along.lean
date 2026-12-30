module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Probe.Menu
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Approximation.Cylinder
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Approximation.Replace
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report.Change
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Smooth.Realization
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Expansion
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform approximation for all readers at a fixed finite moment order. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Probe

open Detect (Row reverseMoment)
open Detect.Approximation (spacing unit values continuous_values values_dependsOn extract cylinder)
open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Length (Band)
open QFTInfra.Foundation
open Stress.Fixed.Construction.Displacement
open scoped Topology

variable {K p : ℕ} {δ : ℝ} {b : ℕ → Band} {r : ℕ → ℕ}

theorem along (hK : 17 ≤ K) (horder : 6 ≤ p) (hδ : 0 < δ) (hr : ∀ i, 0 < r i) (ht : Tendsto r atTop atTop)
    (hm : Tendsto (fun i => (r i : ℝ) * Thermal.m (b i)) atTop (𝓝 0)) :
    ∃ (n : ℕ) (k : ℕ → ℕ), StrictMono k ∧ ∀ᶠ i in atTop,
      Approx K p δ n (b (k i)) (XY.freeState (b (k i))) (r (k i)) := by
  obtain ⟨η,hη,c,hc,C,hC,hg⟩ := Length.Remote.growth Current.bounded_twist
  let S : LatticeFamily := latticeField fun _ => ⟨1,zero_lt_one⟩
  have hS : IsRawField S := isLatticeField _
  obtain ⟨k,P,hk,h⟩ := extract hS hg hη hc hr ht hm
  obtain ⟨γ,c',C',hγ,_,hc',_,hrev⟩ := reverseMoment Current.bounded_twist
  obtain ⟨ε,hε,hs⟩ := Detect.Displacement.Report.small_transfer hγ hc' hrev
    (show 0 < (δ/2)^p / 2^(p-6) by positivity)
  let D := {x : Point 2 | ‖x‖ < 10}
  have hD : IsOpen D := isOpen_lt continuous_norm continuous_const
  have hsub : {x : Point 2 | 3 ≤ ‖x‖ ∧ ‖x‖ ≤ 9} ⊆ D :=
    fun x hx => lt_of_le_of_lt hx.2 (by norm_num)
  obtain ⟨N,Y,hY⟩ := (Infrared.Panel.White.measured h fun i => K * r (k i)).finite
    (half_pos hε) hsub hS (Infrared.Smooth.realization hS h hg hη hc hC hD)
  choose m f col B hf hu hB hw using fun j => cylinder hS hg hη hc (D := D) subset_rfl (Y j)
  choose n hn using fun j => replace_high (hf j) (hu j) (col j) (hB j) (by omega : 0 < p) (half_pos hδ)
  refine ⟨Finset.univ.sup n,k,hk,?_⟩
  have hrk : Tendsto (fun i => r (k i)) atTop atTop := ht.comp hk.tendsto_atTop
  have hKt : Tendsto (fun i => K * r (k i)) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left _ (by omega)) hrk
  have hmk : Tendsto (fun i => ((24 * r (k i) : ℕ) : ℝ) * Thermal.m (b (k i))) atTop (𝓝 0) := by
    have := (hm.comp hk.tendsto_atTop).const_mul 24
    rw [mul_zero] at this
    refine this.congr fun i => ?_
    simp only [Function.comp_apply]
    push_cast
    ring
  filter_upwards [hY,hKt.eventually hs,hmk.eventually_le_const zero_lt_one,
    eventually_all.mpr fun j => hrk.eventually (hw j)] with i hi hsi hmi hwi
  choose w hwb hwe using fun j => hwi j (hr (k i)) (b (k i)) hmi
  have hν : Row (b (k i)) (XY.freeState (b (k i))) := .of_band _
  have hfl : ⌊(spacing (r (k i)) (hr (k i))).val⁻¹⌋₊ = r (k i) := by
    change ⌊((r (k i) : ℝ)⁻¹)⁻¹⌋₊ = _
    rw [inv_inv,Nat.floor_natCast]
  have hp := hi.2
  simp only [Infrared.Panel.outer,Infrared.Panel.inner,hfl] at hp
  let F (j : Fin N) (σ : SpinConfiguration 2) : ℝ := f j (values (4 * r (k i)) (w j) (col j) σ)
  have hF : (fun j σ => (Y j).value ((unit (b (k i)) (r (k i))).val •
      S (spacing (r (k i)) (hr (k i))) σ)) = F := funext fun j => funext fun σ => hwe j σ
  rw [hF] at hp
  refine approx_of_menu hν hK (hr _) horder hδ
    (fun Z hZ hz hb hq => hsi _ _ hν Z hZ hz hb (hq.trans_eq (by ring)))
    (F := F) (fun j => ⟨(hf j).comp (continuous_values _ _ _),fun _ => hu j _⟩)
    (fun j σ τ he => congrArg (f j) (values_dependsOn _ _ _ he)) hp fun j => ?_
  obtain ⟨Z,hZ,hz⟩ := hn j _ _ hν (4 * r (k i)) (by have := hr (k i); omega) (w j) (hwb j)
  exact ⟨Z,Stress.Fixed.Construction.Displacement.Report.Expansion.mono hZ
    (Finset.le_sup (Finset.mem_univ j)),hz _ (by have := Nat.mul_le_mul_right (r (k i)) hK; omega)⟩

theorem near (hK : 17 ≤ K) (horder : 6 ≤ p) (hδ : 0 < δ) : ∃ (n : ℕ) (θ : ℝ), 0 < θ ∧ ∀ᶠ r : ℕ in atTop,
    ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Row β ν →
      (r:ℝ) * Thermal.m β ≤ θ → Approx K p δ n β ν r := by
  by_contra h
  have hN (N : ℕ) : ∃ (r : ℕ) (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)),
      N+1 ≤ r ∧ Row β ν ∧ (r:ℝ) * Thermal.m β ≤ 1/((N:ℝ)+1) ∧ ¬Approx K p δ N β ν r := by
    by_contra hc
    push Not at hc
    exact h ⟨N,1/((N:ℝ)+1),by positivity,eventually_atTop.mpr
      ⟨N+1,fun r hr β ν hν hw => hc r β ν hr hν hw⟩⟩
  choose r β ν hr hν hm hn using hN
  let b (N : ℕ) : Band := ⟨β N,(hν N).band⟩
  have ht : Tendsto r atTop atTop :=
    tendsto_atTop_mono (fun N => (Nat.le_succ N).trans (hr N)) tendsto_id
  have hz : Tendsto (fun i => (r i : ℝ) * Thermal.m (b i)) atTop (𝓝 0) :=
    squeeze_zero (fun i => mul_nonneg (Nat.cast_nonneg _) (m_nonneg (Length.in_band (hν i).band)))
      hm tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n,k,hk,he⟩ := along hK horder hδ (fun i => (Nat.succ_pos i).trans_le (hr i)) ht hz
  obtain ⟨i,hi,hi'⟩ := (he.and (hk.tendsto_atTop.eventually_ge_atTop n)).exists
  apply hn (k i)
  rw [(hν (k i)).state]
  exact hi.mono hi'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Probe
