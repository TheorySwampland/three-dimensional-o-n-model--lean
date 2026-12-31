module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing.Price
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing.Wall

/-! A normalized small prediction of the close pair kills its pairing
with the distant spin. The exponent of the local moment is chosen only
after fixing the outer observation box and the linear functional. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing

open Filter Direction Determinant PhaseDiagram QuantumFieldTheory.SpinField
open Planar.Scaling.Thermal.Detect (Row)
open Planar.Scaling.Thermal.Heated.Rigid.Truncate (high high_nonneg)
open Synchronous (Reading)
open Step (Test spin)
open Line (moveBy)
open Decay.Chain (node)
open scoped Topology

def LegBound (β : ℝ) (F : ℕ → Frame) (N : ℕ → ℕ) : Prop :=
  ∀ᶠ J : ℕ in atTop, ∀ p : ℕ, 128 ≤ p → ∃ Z : ℝ, ∀ᶠ i in atTop, ∀ k : Fin 2,
    high β p (spin (F i).a k) (N i / J) ≤ Z

def Small (β : ℝ) (N : ℕ → ℕ) (X : ℕ → Reading) (d : Fin 3)
    (r : ℕ → ℝ) (a : ℕ → ℕ → ℝ) (o : Bool) (c : ℝ) : Prop :=
  ∀ᶠ J : ℕ in atTop, ∀ p : ℕ, 128 ≤ p → ∀ k : Fin 2,
    Tendsto (fun q : ℕ × ℕ =>
      high β p (arm (XY.freeState β) ((a q.1 q.2)⁻¹ • X q.2) d (distance r N q) o c k)
        (N q.2 / J) / Direction.weight (XY.freeState β) o (distance r N q) (N q.2 / J))
      (atTop.curry atTop) (𝓝 0)

variable {β c : ℝ} {F : ℕ → Frame} {N t : ℕ → ℕ} {X : ℕ → Reading} {T : ℕ → Test}
    {x z : Point} {d : Fin 3} {r : ℕ → ℝ} {a : ℕ → ℕ → ℝ} {o : Bool}
    [NonGaussian.IsBoundaryPhase β]

private theorem interior (x : Point) : ∀ᶠ B : ℕ in atTop, ‖x‖ + 6 ≤ B :=
  tendsto_natCast_atTop_atTop.eventually_ge_atTop _

private theorem scaled {C K Z w v u H G : ℝ}
    (hc : 0 ≤ C) (hk : 0 ≤ K) (hh : 0 ≤ H) (hg : G ≤ Z)
    (hv : |v| ≤ C * (K * H * (K * G))) (hw : w = |u| * H) :
    ‖u * v‖ ≤ w * (C * K * (K * Z)) := by
  rw [Real.norm_eq_abs, abs_mul, hw]
  exact (mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg hk) (mul_nonneg hk hh)) hc))
      (abs_nonneg u)).trans_eq (by ring)

theorem Testable.cancel (htest : Testable β N T) (hμ : Row β (XY.freeState β))
    (hp : AxialPower β) (hs : Scale β F N) (hf : Shifted F N t X) (hxz : x ≠ z)
    (hr : ∀ j, 0 < r j) (ht : Tendsto r atTop (𝓝 0))
    (hl : LegBound β F N) (hb : Small β N X d r a o c) :
    Cancel o (fun i u w => T i ((F i).W u w)) (fun i y u w => T i ((F i).X y * (F i).W u w))
      x z (fun j i => node (N i) (r j • axis d)) r a c := by
  obtain ⟨B,hx,hz,p,C,hp',hC,hL⟩ := ((interior x).and ((interior z).and htest)).exists
  obtain ⟨J,hJ,hsep,hleg,hsmall⟩ :=
    ((eventually_ge_atTop 1).and ((Grid.gap hxz).and (hl.and hb))).exists
  obtain ⟨Z,hZ⟩ := hleg (4*p) (by omega)
  obtain ⟨n,K,hK,hc⟩ := Moment.compare
  obtain ⟨D,hg⟩ := Direction.growth hμ.free hp
  have hN := hs.grow.eventually_ge_atTop J
  have hR := (Grid.radius_grows hs.grow hJ).eventually_ge_atTop n
  have lift {P : ℕ → Prop} (h : ∀ᶠ i in atTop, P i) : ∀ᶠ q : ℕ × ℕ in atTop.curry atTop, P q.2 :=
    eventually_curry_iff.mpr (.of_forall fun _ => h)
  have he := lift (
    hN.and (hR.and (hs.sites.and (hf.move.and (hs.unit.and (hL.and hZ))))))
  have hs' := support hs.grow hf hJ hr ht
  let V (k : Fin 2) (q : ℕ × ℕ) :=
    arm (XY.freeState β) ((a q.1 q.2)⁻¹ • X q.2) d (distance r N q) o c k
  let W (q : ℕ × ℕ) := factor (XY.freeState β) (distance r N q) (F q.2).a (r q.1) o
  let U (k : Fin 2) (q : ℕ × ℕ) :=
    W q * T q.2 (moveBy ((F q.2).site x) (V k q) * magnetic (F q.2) z k)
  have hgrows := (grows hs.grow hr).eventually_gt_atTop 0
  have hcoord (k : Fin 2) : Tendsto (U k) (atTop.curry atTop) (𝓝 0) := by
    let H (q : ℕ × ℕ) := high β (4*p) (V k q) (N q.2/J)
    have hz' : Tendsto (fun q => |W q| * H q) (atTop.curry atTop) (𝓝 0) := by
      refine price_limit (R := fun q => N q.2) (s := distance r N) (α := fun q => (F q.2).a)
        (r := fun q => r q.1) (o := o) hμ.free hg hJ ?_ (hsmall (4*p) (by omega) k)
      filter_upwards [he,hgrows] with q hq hpos
      exact ⟨hq.1,hpos,hr _,Nat.floor_le (mul_nonneg (hr _).le (Nat.cast_nonneg _)),
        hq.2.2.2.2.1,high_nonneg ..⟩
    have hbound := hz'.mul_const (C * K * (K * Z))
    rw [zero_mul] at hbound
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [he,hs'] with q hq hV
    obtain ⟨hN',hR',hsite,_,_,⟨μ,hμ',hO⟩,hZ'⟩ := hq
    exact scaled hC hK.le (high_nonneg ..) (hZ' k)
      (estimate hsite hJ hN' hx hz hsep (hc hμ) hR' (by omega) hμ' hO
        (hV _ (a q.1 q.2) c d o k) k) rfl
  have hsum := tendsto_finsetSum Finset.univ (fun k _ => hcoord k)
  simp only [Finset.sum_const_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [he] with q hq
  obtain ⟨hN',_,hsite,hmove,_⟩ := hq
  obtain ⟨h₁,h₂⟩ := locations (hJ.trans hN') hsite (hr q.1).le x d
  simp only [U, ← Finset.mul_sum]
  exact expand (unit_pos hμ.free _) (by rw [hsite]; exact hmove x)
    h₁ h₂ (T q.2) z (a q.1 q.2) c (r q.1) o

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing
end
