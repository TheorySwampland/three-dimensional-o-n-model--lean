module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Result
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Difference
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm
import UniqueCFT.Conformal.WordVacuum

/-! The terminal charge on a fine mesh supplies both finiteness
and integration on each preceding mesh. A cofinal family of such
bounds suffices for the angular tables of the source. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Real Set StatisticalMechanics
open Loop (Weight patch)
open Loop.Ratio (radius)
open Loop.Time Tip
open Physical (poleValue)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra (Vacuum)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x : H} {η : ℝ × ℝ → ℝ} {i j : ℕ} {ε κ : ℝ}

private theorem coarser (v : Vacuum x) (hM : Seamless M) (hr : Round x M) (hκ : κ ∈ Ioo 1 2)
    (hji : j ≤ i) (hf : ∀ k, 0 < k → k+2 ≤ 12*2^i → slot x M (2^i) k κ ≠ ⊤) :
    ∀ k, 0 < k → k+2 ≤ 12*2^j → slot x M (2^j) k κ ≠ ⊤ := by
  induction i,hji using Nat.le_induction with
  | base => exact hf
  | succ i _ ih =>
    rw [pow_succ'] at hf
    exact ih (finite_prev v hM hr hκ (pow_pos two_pos i) hf)

theorem readable_of_priced [TopologicalSpace.SeparableSpace H] (h : Priced x M η (2^i) ε)
    (v : Vacuum x) (hM : Seamless M) (hr : Round x M)
    (hw : Weight η) (hη : tsupport η ⊆ patch) (hn : 0 ≤ η)
    (hp : Integrable fun z => η z * poleValue x (placed M (orbit z)) (radius z))
    (hji : j ≤ i) : Readable x M η (2^j) := by
  obtain ⟨b,hb,hi,_,hd⟩ := h
  constructor
  · refine hd.mono fun z hz hp' => ?_
    have hm := hM.placed (orbit_pos hp')
    have ht := hr.placed (orbit_pos hp')
    have hk := ratio_mem hp'
    exact coarser v hm ht hk hji (terminal_finite v hm ht hk (pow_pos two_pos i)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hz hp')))
  have hg : Integrable (Tip.gap x M η (2^j)) := by
    refine (hi.const_mul (2*π)).mono' (Tip.measurable_gap v hM hw hη _).aestronglyMeasurable ?_
    filter_upwards [hd] with z hz
    have h₀ : 0 ≤ Tip.gap x M η (2^j) z := mul_nonneg (hn z) (sub_nonneg.mpr (field_le ..))
    rw [Real.norm_of_nonneg h₀]
    exact Tip.gap_le v hM hr hη hn hji (hb z) hz
  exact (hp.sub hg).congr (.of_forall fun z => by simp only [Pi.sub_apply,Tip.gap,mul_sub,sub_sub_cancel])

variable {G : Ground H} {ξ : ℝ → H} {F : ℝ → ℝ} {Δ : ℝ}

theorem reads [TopologicalSpace.SeparableSpace H]
    (hl : Late η G ξ F Δ) (hp : Pole η G ξ F Δ) (hM : Seamless (planeNet G.net))
    (hv : ∀ T, Vacuum (ξ T)) (hr : Turns G ξ F Δ)
    (hw : Weight η) (hη : tsupport η ⊆ patch) (hn : 0 ≤ η) : Reads η G ξ F Δ := by
  refine .of_forall fun _ => ?_
  unfold Pole at hp
  filter_upwards [hp,hl 1 one_pos] with T hT h
  intro j _
  obtain ⟨i,hi,hji⟩ := (h.and_eventually (eventually_ge_atTop j)).exists
  exact readable_of_priced hi (hv T) hM (hr T) hw hη hn hT hji

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Critical.Interaction MeasureTheory NonGaussian StatisticalMechanics
open Loop (Weight patch)
open Loop.Time

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {P : FieldLaw 2} {η : ℝ × ℝ → ℝ}

theorem reads_of_late (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Weight η) (hη : tsupport η ⊆ patch) (hn : 0 ≤ η)
    (hb : OnSource hν hS hp P (Tip.Pole η)) (he : OnSource hν hS hp P (Tip.Late η)) :
    OnSource hν hS hp P (Reads η) := by
  intro hP Δ hs hc t ht hl hz U hu W hW ρ hρ x X r ha G K hD hR
  have hr := turns hν hS hp hP Δ hs hc t ht hl hz U hu W hW ρ hρ x X r K hD hR
  have hb := hb hP Δ hs hc t ht hl hz U hu W hW ρ hρ x X r K hD hR
  have he := he hP Δ hs hc t ht hl hz U hu W hW ρ hρ x X r K hD hR
  let q := Rigid.Special.Axis.MagneticNet.Disk.source hν hS ha hl hz hu hW ht
    (fun n => Real.exp_neg (t n)) K
  let : TopologicalSpace.SeparableSpace
      (Light.Plane.Hilbert hν (Light.Plane.nested_le U hW) (ht.mono_left hu)) :=
    Recovery.Plane.Physical.separable hν hS ha hl hz hu hW ht fun n => Real.exp_neg (t n)
  exact Read.reads he hb ⟨q.planar,q.circles⟩ (fun _ =>
    UniqueCFT.Entropy.PulseWord.Algebra.vacuum (Sphere.vector_norm ..)) hr hw hη hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
