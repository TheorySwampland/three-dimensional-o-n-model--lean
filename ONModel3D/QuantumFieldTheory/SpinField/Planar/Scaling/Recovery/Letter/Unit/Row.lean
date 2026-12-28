module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Unit.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Bump.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Record

/-! Sample a small positive bump against a smooth cutoff of the
unit cube. Every row in this pairing captures the susceptibility
up to the mass of a common thin shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Unit

open MeasureTheory StatisticalMechanics Critical NonGaussian Threshold Metric QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open Stress.Fixed.Construction.Mesh.Root
local notation "Ω" => SpinConfiguration 2

structure Windows (t : ℝ) (f g : RealTest) : Prop where
  pos : 0 < t
  small : t < 1/6
  positive : 0 < ∫ x, f x
  nonneg : ∀ x, 0 ≤ f x
  support : ∀ x, f x ≠ 0 → ‖x‖ ≤ t
  bounded : ∀ x, g x ∈ Set.Icc (0:ℝ) 1
  full : ∀ x, ‖x‖ ≤ 1-t → g x = 1
  cutoff : ∀ x, g x ≠ 0 → ‖x‖ ≤ 1

variable {t : ℝ} {f g : RealTest} {ν : ProbabilityMeasure Ω} {n : ℕ} {x : Site}

theorem windows (ht : 0 < t) (hu : t < 1/6) : ∃ f g, Windows t f g := by
  let b : ContDiffBump (0 : Point 2) := ⟨t/2,t,half_pos ht,half_lt_self ht⟩
  let c : ContDiffBump (0 : Point 2) := ⟨1-t,1,by linarith,by linarith⟩
  let f : RealTest := b.hasCompactSupport.toSchwartzMap b.contDiff
  let g : RealTest := c.hasCompactSupport.toSchwartzMap c.contDiff
  have ho : f 0 ≠ 0 := (show f 0 = 1 from b.one_of_mem_closedBall
    (mem_closedBall.mpr (by rw [dist_self]; exact b.rIn_pos.le))).trans_ne one_ne_zero
  have ha : ∀ x, 0 ≤ f x := fun x => b.nonneg' x
  refine ⟨f,g,ht,hu,f.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    b.hasCompactSupport ha ho,ha,fun x hx => ?_,fun x => ⟨c.nonneg' x,c.le_one⟩,
    fun x hx => c.one_of_mem_closedBall (mem_closedBall.mpr (by rwa [dist_zero_right])),
    fun x hx => ?_⟩
  · exact (dist_zero_right x).symm.trans_le (mem_closedBall.mp
      (b.tsupport_eq.subset (subset_tsupport _ hx)))
  exact (dist_zero_right x).symm.trans_le (mem_closedBall.mp
    (c.tsupport_eq.subset (subset_tsupport _ hx)))

def sample (n : ℕ) (x : Site) := latticePoint (n:ℝ)⁻¹ x

theorem norm_sample (hn : 0 < n) (x : Site) : ‖sample n x‖ = (n:ℝ)⁻¹ * ‖x‖ :=
  norm_sample_site (reciprocal n hn) x

def row (ν : ProbabilityMeasure Ω) (n : ℕ) (g : RealTest) (x : Site) :=
  ∑ y ∈ box n, g (sample n y) * twoPoint ν (y-x)

theorem Windows.span (h : Windows t f g) (hn : 0 < n) (hx : f (sample n x) ≠ 0) :
    ‖x‖ ≤ t * n := by
  have hu := h.support _ hx
  rwa [norm_sample hn,inv_mul_le_iff₀ (Nat.cast_pos.mpr hn),mul_comm (n:ℝ)] at hu

theorem Windows.upper (h : Windows t f g) (hν : IsFreeBoundaryState betaChi ν)
    (hn : 0 < n) (hx : f (sample n x) ≠ 0) :
    row ν n g x ≤ boxSum ν (outside t n) := by
  have hh := h.span hn hx
  refine le_trans (b := ∑ y ∈ box n, twoPoint ν (y-x))
    (Finset.sum_le_sum fun y _ => mul_le_of_le_one_left (twoPoint_nonneg hν _)
      (h.bounded _).2) (sum_spinTwoPoint_le (twoPoint_nonneg hν) ?_)
  intro y hy
  obtain ⟨k,hk⟩ := Stiffness.Twist.norm_eq_natCast (y-x)
  rw [mem_box_norm,hk,Nat.cast_le]
  apply Nat.le_floor
  rw [← hk,add_mul,one_mul]
  exact (norm_sub_le y x).trans (add_le_add (mem_box_norm.mp hy) hh)

theorem Windows.lower (h : Windows t f g) (hν : IsFreeBoundaryState betaChi ν)
    (hn : 0 < n) (hx : f (sample n x) ≠ 0) :
    boxSum ν (inside t n) ≤ row ν n g x := by
  have ht := h.pos
  have hu := h.small
  have hp := Nat.cast_pos (α := ℝ) |>.mpr hn
  have he (y : Site) (hy : y ∈ move x (box (inside t n))) : ‖y‖ ≤ (1-t)*n := by
    have hh := (Block.mem_move_box ..).mp hy
    have hi := hh.trans (Nat.floor_le (show 0 ≤ (1-2*t)*n from
      mul_nonneg (by linarith) hp.le))
    linarith only [hi,h.span hn hx,norm_le_norm_sub_add y x]
  have hs : move x (box (inside t n)) ⊆ box n := fun y hy => mem_box_norm.mpr
    ((he y hy).trans (by nlinarith only [hp,ht]))
  have hh : boxSum ν (inside t n) =
      ∑ y ∈ move x (box (inside t n)), g (sample n y) * twoPoint ν (y-x) := by
    have ha (y : Site) (hy : y ∈ move x (box (inside t n))) : g (sample n y) = 1 :=
      h.full _ (by rw [norm_sample hn,inv_mul_le_iff₀ hp,mul_comm]; exact he y hy)
    rw [show _ = ∑ y ∈ move x (box (inside t n)), twoPoint ν (y-x) from
      Finset.sum_congr rfl (fun y hy => by rw [ha y hy,one_mul])]
    simp only [boxSum,move,Finset.sum_map,Equiv.coe_toEmbedding,show ∀ y, Equiv.addLeft x y = x+y from fun _ => rfl,
      add_sub_cancel_left]
  rw [hh]
  exact Finset.sum_le_sum_of_subset_of_nonneg hs fun y _ _ =>
    mul_nonneg (h.bounded _).1 (twoPoint_nonneg hν _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Unit
end
