module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance.Portion

/-! The site estimate applies to any collection of registered terms
whose joint support lies in the allowed domain. -/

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

omit [NormedSpace ℂ F] in
theorem assemble (h : Registration.BySite T Y)
    {M : Finset J} {q : J → Finset X} (hm : ∀ j ∈ M, q j ∈ T)
    (v : J → A) (hb : 0 ≤ B) (hv : ∀ y, ∑ j ∈ M with y ∈ q j, ‖Y (q j) (v j)‖ ≤ B) :
    ‖∑ j ∈ M, Y (q j) (v j)‖ ≤ B := by
  have he (s : Finset X) :
      Y s (Translation.Vacuum.fold M q v s) = ∑ j ∈ fiber M q s, Y (q j) (v j) := by
    rw [Translation.Vacuum.fold,map_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [(fiber_entry hj).2]
  have hx := h B hb (Translation.Vacuum.fold M q v)
  simp_rw [he] at hx
  have hf : (∑ t ∈ T, ∑ j ∈ fiber M q t, Y (q j) (v j)) = ∑ j ∈ M, Y (q j) (v j) := by
    refine Eq.trans ?_ (sum_fiberwise_of_maps_to hm (fun j => Y (q j) (v j)))
    refine sum_congr rfl fun _ _ => sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [fiber,mem_filter]
  rw [← hf]
  refine hx fun y => ?_
  refine le_trans ?_ (hv y)
  refine le_trans ?_ (fiber_sum (U := id) hm y (fun j => ‖Y (q j) (v j)‖)).le
  exact sum_le_sum fun _ _ => norm_sum_le _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance
end
