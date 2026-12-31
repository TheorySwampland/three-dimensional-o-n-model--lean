module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Derivative.Marked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Derivative.Increment

/-! One projected combination of the primary legs cancels the bare pole exactly and reduces the marked pole to the placement estimates in the original row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row)
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)
open Length.Weak (level level_pos level_sq)
open Heat (cosine)
open Truncate (Strong high high_nonneg)
open Truncate.IR (response shiftedRead)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology

variable {ν μ : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {s : Sequence ν} {β C B N δ ε : ℝ} {a b x y z : Site}
    {K R r T n J k : ℕ} {l : Observable → ℝ}

open Insertion (centered)
open Mark (gap)
open Sequence (Window)

namespace Derivative

variable {i A : ℕ} {u : Site}

def adjust (s : Sequence ν) (i : ℕ) (z y : Site) (d : Fin 3) (b : ℝ) (u : Site) :=
  projection d (fun g => (s.ratio i (z+g.act u) y - b) • s.baseLeg i z y g)

theorem adjust_apply (s : Sequence ν) (i : ℕ) (z y : Site) (d : Fin 3) (b : ℝ)
    (u : Site) (X : Observable) :
    (s.signedLeg i z y d b - adjust s i z y d b u) X =
      ∑ g, sign d g * (s.outerLeg i z y g X - s.ratio i (z+g.act u) y * s.baseLeg i z y g X) := by
  rw [Pi.sub_apply,Sequence.signedLeg,adjust,projection,projection,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem adjust_probe (h : Window s i K A C) (d : Fin 3) (b : ℝ)
    (hx : ∀ g : Flip, z+g.act u ∈ box (K*s.n i)) (hy : y ∈ box (K*s.n i)) :
    (s.signedLeg i z y d b - adjust s i z y d b u) (probe u) = 0 := by
  rw [adjust_apply]
  refine Finset.sum_eq_zero fun g _ => ?_
  have he := h.residual_eq (s.ratio i (z+g.act u) y) (hx g) hy
  rw [Sequence.residual,sub_self,zero_mul] at he
  rw [h.outer_probe,h.base_probe,← mul_div_assoc,← sub_div,he,zero_div,mul_zero]

private theorem small {G L p E : ℝ} (hC : 0 < C) (hL : 0 < L) (hN : 0 < N)
    (hp : 0 < p) (hE : 0 ≤ E) (hl : L^2 ≤ C*p) (hg : |G| ≤ E*L^4*N) :
    |G / (2*p*N)| ≤ E*C*L^2 := by
  rw [abs_div,abs_of_pos (by positivity : 0 < 2*p*N),div_le_iff₀ (by positivity)]
  have ht := mul_le_mul_of_nonneg_left hl (show 0 ≤ E*L^2*N by positivity)
  refine hg.trans ?_
  linarith only [ht,show 0 ≤ E*L^2*N*(C*p) by positivity]

theorem adjust_mark (h : Window s i K A C) (d : Fin 3) (b : ℝ)
    (hx : ∀ g : Flip, z+g.act u ∈ box (K*s.n i)) (hy : y ∈ box (K*s.n i))
    {E : ℝ} (hE : 0 ≤ E)
    (hg : ∀ g : Flip, |gap (s.law i) (dipole (s.a i) (s.b i)) (foot z g) 0
      (dipole (z+g.act u) y)| ≤ E*s.L i^4*s.N i) :
    |(s.signedLeg i z y d b - adjust s i z y d b u) (probe u * centered (s.law i) 0)| ≤
      8*(E*C*s.L i^2) := by
  rw [adjust_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Flip, E*C*s.L i^2 := by
      refine Finset.sum_le_sum fun g _ => ?_
      rw [abs_mul,sign_abs,one_mul,h.marked z y g u (hx g) hy]
      exact small h.pos (Sequence.L_pos h.row) (s.norm _) (h.pair_pos (hx g) hy)
        hE (h.lower _ (hx g) _ hy) (hg g)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,show Fintype.card Flip = 8 by decide,
      nsmul_eq_mul,Nat.cast_ofNat]

theorem adjust_bound (s : Sequence ν) (i : ℕ) (z y : Site) (d : Fin 3) (b : ℝ) (u : Site)
    (hN : 0 ≤ N) (hb : ∀ g : Flip, LegBound (s.β i) R (s.baseLeg i z y g) N)
    (hc : ∀ g : Flip, |s.ratio i (z+g.act u) y - b| ≤ C) :
    LegBound (s.β i) R (adjust s i z y d b u) (8*(C*N)) :=
  LegBound.project d fun g => ((hb g).scale _).weaken (mul_le_mul_of_nonneg_right (hc g) hN)

end Derivative

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local
end
