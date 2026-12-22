module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Label.Far

/-! Enlarge each auxiliary zone to the one-step neighborhood on the mesh of the short dipole. This reserves all reflected tips without changing the local separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Mirror

open MeasureTheory Threshold Dipole Bridge
open NearLeg.Label NearLeg.Mirror
open Qualification (amplitude amplitude_pos)
open Dipole.Label (Far)
open QFTInfra.LatticeMaximalCorrelation (Normal)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {x y u v w : Site} {l r d : ℕ}
    {B C U δ : ℝ}

def lattice (r : ℕ) (x y : Site) := ∃ w : Site, y-x = (r:ℤ) • w

structure Edge (r : ℕ) (x y : Site) : Prop where
  grid : lattice r x y
  length : dist y x = r

theorem Edge.symm (h : Edge r x y) : Edge r y x := by
  obtain ⟨⟨w,hw⟩,hd⟩ := h
  exact ⟨⟨-w,by rw [smul_neg,← hw,neg_sub]⟩,(dist_comm ..).trans hd⟩

theorem Edge.translate (h : Edge r x y) (a : Site) : Edge r (a+x) (a+y) :=
  ⟨by simpa only [lattice,add_sub_add_left_eq_sub] using h.grid,
    by rw [dist_add_left,h.length]⟩

theorem Edge.reflect (h : Edge r x y) (n : Normal) (k : ℤ) :
    Edge r (n.mirror k x) (n.mirror k y) := by
  refine ⟨?_,((n.mirror_isometry k).dist_eq _ _).trans h.length⟩
  obtain ⟨w,hw⟩ := h.grid
  refine ⟨n.mirror 0 w,?_⟩
  rw [n.mirror_eq k y,n.mirror_eq k x,add_sub_add_left_eq_sub,
    sub_sub_sub_comm,← sub_smul,← map_sub,hw,map_zsmul,zsmul_eq_mul (n.ht w) (r:ℤ),Int.cast_id,
    n.mirror_zero,smul_sub,smul_smul]

theorem edge_tip (r : ℕ) (t : Fin 3) (x : Site) : Edge r x (tip r t x) := by
  refine ⟨⟨Pi.single t 1,?_⟩,tip_dist ..⟩
  rw [tip,add_sub_cancel_left]
  funext j
  by_cases he : j = t <;> simp [he]

theorem zone_lattice (h : zone r x u) : lattice r x u := by
  rcases h with rfl|⟨t,rfl⟩
  · exact ⟨0,by simp⟩
  exact (edge_tip r t x).grid

theorem grid_far (hu : lattice r x u) (hv : lattice r x v) (he : u ≠ v) : Far r u v := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hv
  have h : a ≠ b := fun heq => he (sub_left_inj.mp (ha.trans ((heq.symm ▸ hb).symm)))
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  have ht : 1 ≤ dist (a-b) 0 := by
    rw [dist_zero_right,← dist_eq_norm]
    exact (Int.pairwise_one_le_dist hj).trans (dist_le_pi_dist a b j)
  rw [Far,← dist_sub_right u v x,ha,hb,dist_eq_norm,← smul_sub,← dist_zero_right,
    QFTInfra.LatticeMaximalCorrelation.dist_zsmul_zero,Int.cast_natCast,
    abs_of_nonneg (Nat.cast_nonneg _)]
  exact le_mul_of_one_le_right (by positivity) ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Mirror
end
