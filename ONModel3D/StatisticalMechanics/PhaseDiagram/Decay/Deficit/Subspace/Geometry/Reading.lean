module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Geometry.Basis
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Overlap

/-! The projected field and the front readings in the translated mirror overlap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset MeasureTheory Table.Moment

variable {A ε b : ℝ} {R r k : ℕ} {p : ℤ} {M : Mesh A R r p ε}

namespace Basis

variable (P : Basis M k b) {Ω : Type} (Q : Site → Ω → ℝ)

/-- The full vector used for screening. -/
def reading (a : P.Index) (σ : Ω) : ℝ := ∑ x ∈ M.whole, P.vec a x * Q x σ

/-- The coordinates on the mirror are omitted in the reflected overlap. -/
def forward (a : P.Index) : Ω → ℝ := if a.1 = none then 0 else P.reading Q a

/-- The projection of the ordinary field to all retained coordinates. -/
def projected : Site → Ω → ℝ := expand P.vec (P.reading Q)

theorem reading_part (a : P.Index) (σ : Ω) :
    P.reading Q a σ = ∑ x ∈ M.sites a.1, P.vec a x * Q x σ := by
  refine (sum_subset (M.part_subset a.1) fun x _ hx => ?_).symm
  have hz : P.vec a x = 0 := by_contra fun hn => hx (P.support a hn)
  rw [hz, zero_mul]

theorem projected_eq (x : Site) (σ : Ω) :
    P.projected Q x σ = ∑ y ∈ M.whole, P.lowKernel x y * Q y σ := by
  simp only [projected, expand, reading, lowKernel, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

theorem projected_part {i : M.Part} {x : Site} (hx : x ∈ M.sites i) (σ : Ω) :
    P.projected Q x σ = ∑ y ∈ M.sites i, P.E (M.edge i) x y * Q y σ := by
  simp only [P.projected_eq, P.kernel_layer hx]
  have hl := (P.low (M.edge i) (M.edges i).1).toLocal
  have hs := M.complete_part i _ hx
  exact (hl.sum_cell (hs.trans (M.part_subset _)) (fun y => Q y σ)).symm.trans
    (hl.sum_cell hs _)

theorem projected_face {x : Site} (hx : x ∈ surface A R r p) :
    P.projected Q x = Q x := by
  funext σ
  simp only [P.projected_eq, P.kernel_face hx, ite_mul, one_mul, zero_mul, sum_ite_eq,
    ite_eq_left (M.part_subset none hx)]

theorem residual_eq {i : M.Part} {x : Site} (hx : x ∈ M.sites i) (σ : Ω) :
    Q x σ - P.projected Q x σ =
      ∑ y ∈ cell (origin p) (M.edge i) x, ((if x = y then 1 else 0) -
        P.E (M.edge i) x y) * Q y σ := by
  have h := P.low (M.edge i) (M.edges i).1
  rw [P.projected_part Q hx, ← h.toLocal.sum_cell (M.complete_part i _ hx) (fun y => Q y σ)]
  simp only [sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq,
    ite_eq_left (mem_cell_self _ h.side _)]

theorem forward_dot (σ τ : Ω) :
    ∑ a, P.forward Q a σ * P.forward Q a τ =
      ∑ l, ∑ x ∈ M.S l, ∑ y ∈ M.S l, P.E (M.d l) x y * (Q x σ * Q y τ) := by
  rw [Fintype.sum_sigma, Fintype.sum_option]
  simp only [forward, ite_true, Option.some_ne_none, ite_false, Pi.zero_apply,
    mul_zero, sum_const_zero, zero_add]
  refine sum_congr rfl fun l _ => ?_
  simp only [P.reading_part Q, Mesh.sites, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y hy => ?_
  have he : ∑ a, P.vec ⟨some l, a⟩ x * P.vec ⟨some l, a⟩ y = P.E (M.d l) x y :=
    (P.frame (some l)).kernel x hx y hy
  rw [← he, sum_mul]
  exact sum_congr rfl fun _ _ => by ring

section Regularity

variable [MeasurableSpace Ω] {Q : Site → Ω → ℝ}

theorem reading_bounded (h : ∀ x, Bounded (Q x)) (a : P.Index) :
    Bounded (P.reading Q a) := Bounded.sum _ fun x => (h x).const_mul _

theorem forward_bounded (h : ∀ x, Bounded (Q x)) (a : P.Index) :
    Bounded (P.forward Q a) := by
  rw [forward]
  split
  · exact Bounded.const 0
  · exact P.reading_bounded h a

theorem projected_bounded (h : ∀ x, Bounded (Q x)) (x : Site) :
    Bounded (P.projected Q x) := expand_bounded (P.reading_bounded h) x

end Regularity

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem coarse_eq : coarse i j ν R P.onSites = P.reading (signalAt i j ν R) := by
  funext a σ
  exact sum_coe_sort M.whole (fun x => P.vec a x * signalAt i j ν R x σ)

theorem forward_support (a : P.Index) :
    DependsOn (P.forward (signalAt i j ν R) a) {x | p ≤ x 0} := by
  intro σ τ he
  rw [forward]
  split
  · rfl
  refine sum_congr rfl fun x hx => congrArg _ ?_
  have hx' : p ≤ x 0 := by
    have h := (mem_front₀.mp (M.whole_range hx)).1
    omega
  simp only [signalAt, amp, he x hx']

theorem forward_continuous (a : P.Index) :
    Continuous (P.forward (signalAt i j ν R) a) := by
  rw [forward]
  split
  · exact continuous_const
  exact continuous_finsetSum _ fun x _ => continuous_const.mul
    (Mirror.signal_continuous i j ν R x)

end Basis

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
