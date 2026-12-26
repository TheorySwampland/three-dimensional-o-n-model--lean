module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Removal.Contraction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Limit.Scale

/-! A designated pair in a magnetic word. Its error sum retains the
actual residual word for every possible other partner. This form passes
through relabeling, separate positive units and limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top

open Filter
open Removal (mark mark_map)
open scoped Topology

variable {I J : Type} {F : Stable.Data I}

def Edge (F : Stable.Data I) (a b : I) (p n : List I) : Prop :=
  |(F (a::p) (b::n)).re - (F [a] [b]).re * (F p n).re| ≤
    mark (fun t m => (F [t] [b]).re * (F (a::m) n).re) p

theorem Edge.pull (u : J → I) {a b : J} {p n : List J}
    (h : Edge F (u a) (u b) (p.map u) (n.map u)) :
    Edge (fun p n => F (p.map u) (n.map u)) a b p n := by
  rw [Edge,mark_map] at h
  exact h

variable {a b : I} {p n : List I}

theorem Edge.scale (h : Edge F a b p n) (r s : I → ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Edge (Stable.scaled F r s) a b p n := by
  let c := r a * (p.map r).prod * (s b * (n.map s).prod)
  have hp : 0 ≤ (p.map r).prod := List.prod_nonneg fun x hx => by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact hr i
  have hn : 0 ≤ (n.map s).prod := List.prod_nonneg fun x hx => by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact hs i
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg (hr a) hp) (mul_nonneg (hs b) hn)
  simp only [Edge,Stable.scaled,Complex.re_ofReal_mul,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one]
  have he : r a * s b * (F [a] [b]).re * ((p.map r).prod * (n.map s).prod * (F p n).re) =
      c * ((F [a] [b]).re * (F p n).re) := by unfold c; ring
  rw [he,← mul_sub,abs_mul,abs_of_nonneg hc]
  refine (mul_le_mul_of_nonneg_left h hc).trans_eq ?_
  rw [mark,mark,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : (p.map r).prod = r (p.get i) * ((p.eraseIdx i.val).map r).prod :=
    ((List.getElem_cons_eraseIdx_perm i.isLt).map r).prod_eq.symm
  unfold c
  rw [hi]
  ring

theorem Edge.of_tendsto {α : Type*} {L : Filter α} [L.NeBot]
    {A : α → Stable.Data I} (h : ∀ᶠ i in L, Edge (A i) a b p n)
    (ht : ∀ p n, Tendsto (fun i => A i p n) L (𝓝 (F p n))) : Edge F a b p n := by
  have hr (p n : List I) : Tendsto (fun i => (A i p n).re) L (𝓝 (F p n).re) :=
    (Complex.continuous_re.tendsto _).comp (ht p n)
  exact le_of_tendsto_of_tendsto
    ((hr (a::p) (b::n)).sub ((hr [a] [b]).mul (hr p n))).abs
    (tendsto_finsetSum _ fun i _ => (hr [p.get i] [b]).mul (hr (a::p.eraseIdx i.val) n)) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top
end
