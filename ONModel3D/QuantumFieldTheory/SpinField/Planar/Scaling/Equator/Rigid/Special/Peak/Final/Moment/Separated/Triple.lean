module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Separated.Layout
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Apply product control in the three disjoint boxes. The two magnetic sites use the aperture scale and the source center uses the full transfer scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Separated

open Filter Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Tail
open Price (Hole Paid)

variable {F : Frame} {X Y : Observable} {f g : Point 2 → ℝ}
    {z j : Site} {A B C D J K L M P R k u v w : ℝ}
open Stress.Fixed.Construction
open Gap.Infinity (reduced)
open Source.Tail.Outer (hole index)
variable {r : ℝ} {ν : Mesh.Grid.Law}

variable (h : Layout F z j r)
include h

theorem Layout.separate : 10*((index F r:ℝ)+index F r) < ‖z‖ := by
  have hh := mul_le_mul_of_nonneg_right h.apart (exp_pos F.t).le
  rw [Frame.position_norm,div_mul_cancel₀ _ (exp_pos F.t).ne'] at hh
  have ht := h.small.inner.2.1
  unfold index
  unfold hole at *
  linarith only [hh,ht,h.outer.large]

theorem Layout.cross :
    10*((index F r:ℝ)+Count.inner (exp F.t) r) < ‖j‖ ∧
    10*((index F r:ℝ)+Count.inner (exp F.t) r) < dist z j := by
  have hh := mul_le_mul_of_nonneg_right h.left (exp_pos F.t).le
  have hl := mul_le_mul_of_nonneg_right h.right (exp_pos F.t).le
  rw [Frame.position_norm,div_mul_cancel₀ _ (exp_pos F.t).ne'] at hh
  rw [dist_site] at hl
  have ht := h.small.inner.2.1
  unfold index
  unfold hole at *
  constructor <;> linarith only [hh,hl,ht,h.outer.inner.2.1,h.outer.large]

theorem Layout.cubes :
    Gap.Compact.ApartAt ![0,z,j] ![index F r,index F r,Count.inner (exp F.t) r] := by
  intro i k hne
  have hs := h.separate
  obtain ⟨ha,hb⟩ := h.cross
  have hc := dist_comm z j
  fin_cases i <;> fin_cases k <;> simp at hne ⊢ <;> linarith only [hs,ha,hb,hc]

theorem Layout.vacuum (hc : Gap.Compact.ProductControl F.ν C) (hp : Holes F z (hole r) P) :
    |Asymmetric.vacuum F z| ≤ C^2 * P^2 := by
  rw [pow_two P]
  exact Gap.Infinity.two_box hc (le_trans (by norm_num) h.index_two) h.separate
    hp.bounded hp.bounded hp.support hp.support hp.price hp.price

theorem Layout.triple (hc : Gap.Compact.ProductControl F.ν C) (hC : 0 < C)
    (hp : Holes F z (hole r) P) (hx : IsBoundedObservable X)
    (hs : DependsOn X (box (Count.inner (exp F.t) r) : Set Site))
    (hk : prediction X (Count.inner (exp F.t) r) ≤ K) :
    |Gap.pairing F.ν (pair F z) (shift j X)| ≤ C^3 * (P^2 * K) := by
  let a := ![F.A,F.A,X]
  let n := ![index F r,index F r,Count.inner (exp F.t) r]
  have hn : ∀ i, 2 ≤ n i := by
    intro i
    fin_cases i
    · exact le_trans (by norm_num) h.index_two
    · exact le_trans (by norm_num) h.index_two
    exact le_trans (by norm_num) h.center_two
  have hb : ∀ i, IsBoundedObservable (a i) := by
    intro i
    fin_cases i
    · exact hp.bounded
    · exact hp.bounded
    exact hx
  have hv : ∀ i, DependsOn (a i) (box (n i) : Set Site) := by
    intro i
    fin_cases i
    · exact hp.support
    · exact hp.support
    exact hs
  have he : Transfer.productWord F.ν a ![0,z,j] = Gap.pairing F.ν (pair F z) (shift j X) := by
    have ht (σ : SpinConfiguration 2) : QFTInfra.LatticeMaximalCorrelation.translate 0 σ = σ := by
      funext i
      simp [QFTInfra.LatticeMaximalCorrelation.translate]
    simp only [Transfer.productWord,Fin.prod_univ_succ,Fin.prod_univ_zero,
      Matrix.cons_val_zero,Matrix.cons_val_succ,mul_one,ht,a,← mul_assoc]
    rfl
  have hw := hc hn h.cubes hb hv
  rw [he] at hw
  simp only [n,a,Fin.prod_univ_succ,Fin.prod_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,
    mul_one,← mul_assoc] at hw
  rw [mul_assoc (C^3),mul_assoc (C^3)] at hw
  rw [pow_two P]
  have hP := (prediction_nonneg ..).trans hp.price
  refine hw.trans (mul_le_mul_of_nonneg_left ?_ (pow_pos hC 3).le)
  exact mul_le_mul (mul_le_mul hp.price hp.price (prediction_nonneg ..) hP) hk
    (prediction_nonneg ..) (mul_self_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Separated
end
