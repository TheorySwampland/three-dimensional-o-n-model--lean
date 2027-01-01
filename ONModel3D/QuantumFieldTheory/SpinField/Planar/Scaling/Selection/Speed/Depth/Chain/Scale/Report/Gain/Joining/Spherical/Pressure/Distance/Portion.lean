module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance.Anchor

/-! Each exact-size group is paid by the connected envelope at
one root. The estimate still applies to arbitrary subsets of a group. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance


open Reference Translation.Vacuum Fusion Finset
open Real (exp)
open scoped Classical

variable {I J X A F : Type} [CommSemiring A]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {G : Gas I} {H : Gas X} {S : Finset I} {T : Finset (Finset X)}
    {P : J → Type} [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℂ (P j)]
    {d : I → ℕ} {l : J → ℕ} {U : I → Finset X} {N : X → Finset X}
    {B α : ℝ} {K : ∀ j, P j → A} {Y : Finset X → A →+ F}
    {r : Registration (blocks G) (pieces G S) H T J}

theorem portion (h : r.Priced K Y (α-1) l) {p : ∀ j, P j}
    (hb : Budget (touch H r.site) r.domain r.site l (Registration.scaled p α l) B)
    {k : ℕ} {M : Finset (Finset J)}
    (hm : ∀ t ∈ M, t ∈ sets H r.domain r.site ∧
      (lift (blocks G) r.label).Allowed t ∧ volume l t = k)
    (y : X) :
    ∑ t ∈ M with y ∈ t.biUnion r.site,
      ‖Y (t.biUnion r.site) (∏ j ∈ t, K j (p j))‖ ≤ exp (-(k:ℝ))*(2*B) := by
  have he := hb.anchor y
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)
  rw [mul_sum]
  have hs : M ⊆ sets H r.domain r.site := fun t ht => (hm t ht).1
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hs)
    (fun t _ _ => mul_nonneg (Real.exp_pos _).le (mul_nonneg
      (prod_nonneg fun j _ => hb.nonneg j) (Real.exp_pos _).le)))
  refine sum_le_sum fun t ht => ?_
  obtain ⟨ht,ha,hk⟩ := hm t (mem_filter.mp ht).1
  exact (spare h p ht ha).trans_eq (by rw [hk])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance
end
