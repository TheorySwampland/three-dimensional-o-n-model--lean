module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Receive
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Pad
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Auxiliary
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Finite.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Window.Induction

/-! The damaged state of a residual graph read against the free state. All
words without the weak leg are at most their free values, and the three point
reading with two pads is bounded by one short mark of the pad scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive

open MeasureTheory Bridge Bridge.Arm Bridge.Occupation Relative.Weak Relative
open StatisticalMechanics.PhaseDiagram XY
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold (axial boxDensity betaChi_pos)
open NearLeg (width)
open Qualification (amplitude)
open Critical (slidingConstant)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Λ : Finset Site} {r : ↥Λ → ℝ}
  {X Y : List Site} {w t x y z : Site} {ρ : ℝ} {j : ℕ}

local notation "G" => freeGraph betaChi_pos.le Λ

theorem read_source_le (hν : IsFreeBoundaryState betaChi ν) (hr : r ≤ 1) (h0 : (0:Site) ∈ Λ)
    (hs : ∀ z ∈ X++Y, z ∈ Λ) (hw : w ∈ Λ) (ht : t ∈ Λ) :
    (state r h0).read (Weak.source X Y w t) ≤ Dipole.corr ν (Weak.source X Y w t) := by
  have hm (L : List Site) (hl : L ⊆ X++Y) : (L.map (retract h0)).map Subtype.val = L := by
    rw [List.map_map]
    refine List.map_congr_left ?_ |>.trans (List.map_id L)
    exact fun x hx => retract_val h0 (hs x (hl hx))
  unfold state State.ofGraph
  refine (strong hν hr _).trans_eq ?_
  simp only [Weak.source,map_mul,map_div,map_pow,relabel_evaluation,relabel_labels,
    hm X (fun _ hz => List.mem_append_left _ hz),hm Y (fun _ hz => List.mem_append_right _ hz),
    retract_val h0 hw,retract_val h0 ht]

theorem pair_far (hν : IsFreeBoundaryState betaChi ν) (hr : r ≤ 1) (h0 : (0:Site) ∈ Λ)
    (hx : x ∈ Λ) (hy : y ∈ Λ) {n : ℕ} (h : (n:ℝ) ≤ ‖x - y‖) :
    (state r h0).pair x y ≤ axial ν n :=
  (pair_full hν hr h0 hx hy).trans (Threshold.twoPoint_le_axial_of_norm hν h)

theorem visit_far (hν : IsFreeBoundaryState betaChi ν) (hr : r ≤ 1) (h0 : (0:Site) ∈ Λ)
    {Z : ℝ} (hZ : NearLeg.Control ν ρ j Z) (hZ' : 0 ≤ Z)
    (hx : x ∈ Λ) (hy : y ∈ Λ) (hz : z ∈ Λ) (h₁ : (2:ℝ)^j ≤ ‖y - x‖) (h₂ : (2:ℝ)^j ≤ ‖z - x‖) :
    (state r h0).visit x y z ≤ Z * slidingConstant * boxDensity ν (2^j) * width ν ρ j := by
  refine (visit_full hν hr h0 hx hy hz).trans ?_
  rw [NearLeg.Mirror.center hν]
  refine (hZ _ _ h₁ h₂).trans ?_
  have hd : boxDensity ν (Charge.Tail.radius (z-x)) ≤ slidingConstant * boxDensity ν (2^j) := by
    refine density_far hν (by positivity) ?_
    have h₃ : ((2^j : ℕ) : ℝ) ≤ (Charge.Tail.radius (z-x) : ℝ) := by
      rw [Charge.Tail.radius_sub,dist_eq_norm]
      exact_mod_cast h₂
    exact_mod_cast h₃
  have hw := (NearLeg.width_pos hν ρ j).le
  calc Z * boxDensity ν (Charge.Tail.radius (z-x)) * width ν ρ j
      ≤ Z * (slidingConstant * boxDensity ν (2^j)) * width ν ρ j := by gcongr
    _ = _ := by ring

theorem spaced_mono {P : List Site} {d d' r : ℕ} (s : Spaced P t d r) (h : d' ≤ d) (hr : r ≤ d') :
    Spaced P t d' r :=
  ⟨s.pos,hr,s.spread.imp fun hf => hf.mono (by omega),s.last⟩

theorem norm_far {a b c : Site} {n : ℝ} (h : n + 2*(2:ℝ)^j ≤ dist a b)
    (hb : ‖c - b‖ ≤ (2:ℝ)^j) : n + (2:ℝ)^j ≤ ‖a - c‖ := by
  have h1 := norm_add_le (a - c) (c - b)
  rw [sub_add_sub_cancel,← dist_eq_norm] at h1
  have h2 : (0:ℝ) ≤ (2:ℝ)^j := by positivity
  linarith only [h,h1,hb,h2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive
end
