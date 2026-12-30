module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Corner.Region
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Stable

/-! A corner sum restricted to a small window collapses to the
value on that window. If a lower face lies beyond the window, its two
choices give equal terms with opposite signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial

open Finset StatisticalMechanics Carrier
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open scoped Classical

variable {R d n ℓ t u b : ℕ} {i j v : Site} {S T : Finset Site} {g : Fin 3 → Bool}

private theorem corner_off (F : Finset Site → ℝ) (hT : T ⊆ move i (box t))
    {a : Fin 3} (ha : v a < i a - (t:ℤ)) (b : Site) :
    (∑ g : Fin 3 → Bool, sign g * F (cells (v + step g) b ∩ T)) = 0 := by
  let X (g : Fin 3 → Bool) := F (cells (v + step g) b ∩ T)
  have he (g : Fin 3 → Bool) : X g - X (Tier.flip a g) = 0 := by
    refine sub_eq_zero.mpr (congrArg F ?_)
    ext j
    rw [mem_inter,mem_inter]
    refine and_congr_left fun hj => ?_
    rw [mem_cells,mem_cells]
    refine forall_congr' fun k => and_congr_left fun _ => ?_
    by_cases hk : k = a
    · subst k
      have hj' := abs_le.mp (in_window.mp (hT hj) a)
      simp only [Pi.add_apply,step]
      split_ifs <;> omega
    simp only [Pi.add_apply,step,Tier.flip,Function.update_of_ne hk]
  have hp := Tier.pair_sum a X
  simp only [he,smul_eq_mul,mul_zero,sum_const_zero] at hp
  exact hp

private theorem corner_top (F : Finset Site → ℝ) (hT : T ⊆ move i (box t))
    (hD : T ⊆ box d) (hℓ : 2*t ≤ ℓ) (v : Site) :
    (∑ g : Fin 3 → Bool, sign g * F (cornerBox ℓ v g ∩ T)) =
      corners (fun w => F (cells w (fun _ => (d:ℤ)) ∩ T)) v := by
  by_cases hv : ∀ a, i a - (t:ℤ) ≤ v a
  · refine sum_congr rfl fun g _ => congrArg (sign g * ·) (congrArg F ?_)
    ext j
    rw [mem_inter,mem_inter]
    refine and_congr_left fun hj => ?_
    rw [cornerBox,mem_cells,mem_cells]
    refine forall_congr' fun k => and_congr_right fun _ => ?_
    have hj' := abs_le.mp (in_window.mp (hT hj) k)
    have hj'' := (box_mem_iff _ _).mp (hD hj) k
    have := hv k
    rw [Pi.add_apply]
    omega
  obtain ⟨a,ha⟩ := not_forall.mp hv
  exact (corner_off F hT (lt_of_not_ge ha) _).trans (corner_off F hT (lt_of_not_ge ha) _).symm

theorem cornerSum_inter (F : Finset Site → ℝ) (hf : F ∅ = 0)
    (hT : T ⊆ move i (box t)) (hD : T ⊆ box d) (hℓ : 2*t ≤ ℓ) :
    cornerSum d ℓ (fun B => F (B ∩ T)) = F T := by
  let G (w : Site) := F (cells w (fun _ => (d:ℤ)) ∩ T)
  have hg (w : Site) (hw : ∃ a, (d:ℤ) < w a) : G w = 0 := by
    obtain ⟨a,ha⟩ := hw
    have he : cells w (fun _ => (d:ℤ)) ∩ T = ∅ := by
      refine eq_empty_of_forall_notMem fun j hj => ?_
      have hh := mem_cells.mp (mem_inter.mp hj).1 a
      omega
    unfold G
    rw [he,hf]
  refine Eq.trans (sum_congr rfl fun v _ => corner_top F hT hD hℓ v)
    ((corners_sum d G hg).trans (congrArg F (inter_eq_right.mpr fun j hj => ?_)))
  exact mem_cells.mpr ((box_mem_iff _ _).mp (hD hj))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
