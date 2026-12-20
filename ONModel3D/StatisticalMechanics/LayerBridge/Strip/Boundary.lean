module

public import ONModel3D.StatisticalMechanics.LayerBridge.Strip.Induced
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Bond

/-! Pinning the collar to a common angle leaves the inner XY specification
times a constant, os/vector/bridge.md, lines 21–26 and 52–59. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip

open PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  {p : Site →+ T} {D Q : Finset Site}

theorem induced_boundary (hp : Set.InjOn p (neighborhood Q : Set Site))
    (h : neighborhood D ⊆ Q) (β : ℝ) (ρ : T → ℝ) (a : Circle) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : T → Circle,
      Twist.graphWeight Prod.fst (torusTarget p) (induced β p ρ Q)
        (Twist.fixAngles ((Q \ D).image p) (fun _ => a) z) =
      XY.angleWeight (XY.bondCharge D) (Amplitude.coupling β D (fun x => ρ (p x)))
        (XY.bondPhase D (fun _ => XY.point.symm a)) (fun x => z (p x.val)) * c := by
  let J := (incidentBonds D).image (torusEdge p)
  refine ⟨Real.exp (∑ e ∈ Jᶜ, induced β p ρ Q e), Real.exp_pos _, fun z => ?_⟩
  let y := Twist.fixAngles ((Q \ D).image p) (fun _ => a) z
  have hQ := hp.mono (subset_neighborhood Q)
  have hpin (t : T) (ht : t ∈ Q.image p) (hn : t ∉ D.image p) : y t = a := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    have hd : x ∉ D := fun hx => hn (Finset.mem_image_of_mem p hx)
    exact ite_eq_left (Finset.mem_image_of_mem p (Finset.mem_sdiff.mpr ⟨hx, hd⟩))
  have hy (x : Site) (hx : x ∈ Q) :
      y (p x) = XY.inside D x (fun i => z (p i.val)) *
        XY.outside D (fun _ => XY.point.symm a) x := by
    by_cases hd : x ∈ D
    · have hn : p x ∉ (Q \ D).image p := by
        intro he
        obtain ⟨v, hv, hvx⟩ := Finset.mem_image.mp he
        obtain ⟨hvQ, hvD⟩ := Finset.mem_sdiff.mp hv
        exact hvD (hQ hvQ hx hvx ▸ hd)
      simp only [y, Twist.fixAngles, ite_eq_right hn, XY.inside, dite_eq_left hd,
        XY.outside, ite_eq_left hd, mul_one]
      rfl
    · have hm := Finset.mem_image_of_mem p (Finset.mem_sdiff.mpr ⟨hx, hd⟩)
      simp [y, Twist.fixAngles, hm, XY.inside, XY.outside, hd]
  change Real.exp (∑ e, induced β p ρ Q e * XY.re (y e.1 / y (torusTarget p e))) = _
  rw [XY.angleWeight, ← Real.exp_add, ← Finset.sum_add_sum_compl J]
  apply congrArg Real.exp
  congr 1
  · unfold J
    rw [Finset.sum_image (torusEdge_injOn (hQ.mono h)), ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun e _ => ?_
    obtain ⟨hl, hr⟩ := endpoints_mem e.property
    have ht : torusTarget p (torusEdge p e.val) = p (target e.val) := by
      simp [torusTarget, torusEdge, target]
    have hm : (torusEdge p e.val).1 ∈ Q.image p ∧
        torusTarget p (torusEdge p e.val) ∈ Q.image p :=
      ⟨Finset.mem_image_of_mem p (h hl), ht.symm ▸ Finset.mem_image_of_mem p (h hr)⟩
    rw [induced, ite_eq_left hm, coupling, ht, show (torusEdge p e.val).1 = p e.val.1 from rfl,
      hy _ (h hl), hy _ (h hr), mul_div_mul_comm, mul_assoc β]
    rfl
  · refine Finset.sum_congr rfl fun e he => ?_
    have hn := not_or.mp (mt (torus_edge_mem p D e).mpr (Finset.mem_compl.mp he))
    by_cases hm : e.1 ∈ Q.image p ∧ torusTarget p e ∈ Q.image p
    · rw [hpin _ hm.1 hn.1, hpin _ hm.2 hn.2, div_self', show XY.re 1 = 1 from rfl, mul_one]
    · simp only [induced, ite_eq_right hm, zero_mul]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip
end
