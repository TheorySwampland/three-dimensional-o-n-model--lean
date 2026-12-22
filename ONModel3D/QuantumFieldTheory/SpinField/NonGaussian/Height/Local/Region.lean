module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Local.Cell

/-! All local estimates use the same finite volume and the same radius table at entrance. The enlargement required by the estimates can be fixed before taking the exhaustion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Local

open Filter MeasureTheory Budget Bridge Threshold Crossing
open Bridge.Prediction (region mem_region region_mono observedSites mem_observedSites)
open Relative (points block block_dist)
open Relative.Probe (points_in points_card lifted_points frame frame_inside frame_outside)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open scoped ENNReal
variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {Λ : Finset Site} {s : Segment} {x y z : Site} {n i j N L D : ℕ}
    {a b w : ↥Λ} {q : ↥Λ → ℝ} {T Y : Finset ↥Λ}
    {K A η δ ρ : ℝ}
local notation "G" => freeGraph betaChi_pos.le Λ

structure Intact (q : ↥Λ → ℝ) (x : Site) (R : ℕ) : Prop where
  origin : (0:Site) ∈ Λ
  inside : region x R ⊆ Λ
  nonneg : 0 ≤ q
  upper : q ≤ 1
  clean : ∀ z : ↥Λ, z.val ∈ region x R → q z = 1

variable {R r M : ℕ}

theorem Intact.mono (h : Intact q x R) (hr : r ≤ R) : Intact q x r :=
  ⟨h.origin,(region_mono _ hr).trans h.inside,h.nonneg,h.upper,fun z hz =>
    h.clean z (region_mono _ hr hz)⟩

theorem Intact.frame (h : Intact q x (M*2^i)) {B : ℕ} (hB : Prediction.Shrink ν B)
    (hν : IsFreeBoundaryState betaChi ν) (hM : B*16 ≤ M) :
    frame x i ⊆ Λ ∧ Relative.Pristine ν q (observedSites Λ (frame x i)) := by
  have hi := h.mono (show B * (16*2^i) ≤ M*2^i by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hM)
  exact Relative.Probe.frame_lower hν hB hi.inside hi.nonneg fun _ hz =>
    hi.clean _ (mem_region.mpr hz)

theorem near (hz : z ∈ region x R) : Inside (point x) (R:ℝ) (point z) := by
  have h := Critical.mem_box_norm.mp (mem_region.mp hz)
  intro j
  change |(z j:ℝ) - (x j:ℝ)| ≤ _
  simpa [Int.norm_eq_abs] using (norm_le_pi_norm (z-x) j).trans h

theorem inside_region (hz : Inside (point x) (R:ℝ) (point z)) : z ∈ region x R := by
  rw [mem_region,box_mem_iff]
  intro j
  have h : |(z j:ℝ) - (x j:ℝ)| ≤ R := hz j
  rw [Pi.sub_apply]
  exact_mod_cast abs_le.mp h

theorem centered (hx : x ∈ region y (M*2^n)) (hk : (M:ℝ)+1 ≤ K) :
    enlarged K n y x := by
  refine ((inside_cell n y).trans (near hx)).mono ?_
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_two]
  linarith only [mul_le_mul_of_nonneg_right hk (show 0 ≤ (2:ℝ)^n by positivity),
    show 0 < (2:ℝ)^n by positivity]

def Room (Λ : Finset Site) (L N M : ℕ) :=
  (0:Site) ∈ Λ ∧ ∀ b ∈ ends Λ L (2^N), region b.val (M*2^N) ⊆ Λ

theorem room (L N M : ℕ) : ∀ᶠ V : Finset Site in atTop, Room V L N M := by
  filter_upwards [eventually_ge_atTop ({0} : Finset Site),
    (eventually_all_finset (box ((L+1)*2^N))).mpr fun x _ => eventually_ge_atTop
      (region x (M*2^N))] with V h0 h
  refine ⟨h0 (Finset.mem_singleton_self _),fun i hi => h i.val ?_⟩
  rw [box_mem_iff]
  intro j
  have hj := (mem_ends.mp hi).2 j
  exact ⟨hj.1,hj.2.le⟩

theorem Room.sub (h : Room Λ L N M) (hb : b ∈ ends Λ L (2^N)) (hn : n ≤ N) :
    region b.val (M*2^n) ⊆ Λ :=
  (region_mono _ (Nat.mul_le_mul_left M (Nat.pow_le_pow_right (by decide) hn))).trans (h.2 b hb)

theorem Room.intact (h : Room Λ L N M) (hb : b ∈ ends Λ L (2^N)) (hn : s.v ≤ N)
    (hk : (M:ℝ)+1 ≤ K) (he : Entered G 1 (Experiment.parent Subtype.val K s b) a q) :
    Intact q b.val (M*2^s.v) :=
  ⟨h.1,h.sub hb hn,he.nonnegative,he.decrease,fun _ hz => he.intact _ (centered hz hk)⟩

theorem pole_outside (hK : 0 ≤ K) (hD : K + 2 ≤ (D:ℝ)) (ha : a.val = -pole D (2^N))
    (hb : b ∈ ends Λ L (2^N)) (hn : n ≤ N) :
    ¬enlarged K n b.val a.val := by
  intro h
  have hh : (b.val 0:ℝ) - (a.val 0:ℝ) ≤ (2:ℝ)^n / 2 + K*2^n :=
    (abs_le.mp (((inside_cell n b.val).symm.trans h).symm 0)).2
  have hm : -((2:ℝ)^N) ≤ b.val 0 := by exact_mod_cast (mem_ends.mp hb).1.1
  rw [ha,Pi.neg_apply,pole,Pi.single_eq_same,Int.cast_neg,Int.cast_natCast,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_two] at hh
  linarith only [hm,hh,dyadic_le hn,mul_le_mul_of_nonneg_left (dyadic_le hn) hK,
    mul_le_mul_of_nonneg_right hD (show 0 ≤ (2:ℝ)^N by positivity),
    show 0 < (2:ℝ)^N by positivity]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Local
end
