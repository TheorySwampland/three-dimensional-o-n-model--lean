module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Angular

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial.Mirror

/-! Compatibility of the exterior measurement at two magnifications
for a vector of radial degree three. -/

open Multiple.Expansion

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ r s t : ℝ} {n : ℕ}
    {x : Point 2} {y : Config 2 n} {v : Space G Δ}

theorem flow_outer (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (l : Fin n → Fin 2) (hy : Function.Injective y)
    (hd : ∀ i, 1 < radius (y i)) (ht : UnitRadius t) :
    outerState G Δ l (t⁻¹ • y) =
      energy Δ n t • flow G Δ t (outerState G Δ l y) := by
  have he : inversion ∘ (t⁻¹ • y) = t • (inversion ∘ y) := by
    funext i
    rw [Function.comp_apply,Pi.smul_apply,inv_scale (inv_pos.mpr ht.1),inv_inv]
    rfl
  have hg : Good (inversion ∘ y) := (external l hy hd).good
  change size Δ (inversion ∘ (t⁻¹ • y)) • state G Δ l (inversion ∘ (t⁻¹ • y)) =
    energy Δ n t • flow G Δ t (size Δ (inversion ∘ y) • state G Δ l (inversion ∘ y))
  rw [he,size_scale Δ ht.1,map_smul,flow_state hc hb ht l hg]
  module

theorem measure_increase (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hv : Eigen G Δ 3 v) (l : Fin n → Fin 2) (hy : Function.Injective y)
    (hr : 0 < r) (hd : ∀ i, 1 < radius (magnify r (x,y) i))
    (hrs : r ≤ s) :
    Multiple.Expansion.measure G Δ l s x y v = Multiple.Expansion.measure G Δ l r x y v := by
  have hs := hr.trans_le hrs
  let t := r/s
  have ht : UnitRadius t := ⟨div_pos hr hs,(div_le_one hs).mpr hrs⟩
  have he : magnify s (x,y) = t⁻¹ • magnify r (x,y) := by
    funext i
    change s • (y i-x) = (r/s)⁻¹ • r • (y i-x)
    rw [smul_smul,inv_div,div_mul_cancel₀ _ hr.ne']
  have hm : s^((n:ℝ)*Δ+3) * energy Δ n t * t^(3:ℝ) = r^((n:ℝ)*Δ+3) := by
    rw [energy_eq Δ n ht.1,mul_assoc,← Real.rpow_add ht.1,← Real.mul_rpow hs.le ht.1.le]
    rw [show s*t = r by exact mul_div_cancel₀ _ hs.ne']
  rw [Multiple.Expansion.measure,Multiple.Expansion.measure,innerSL_apply_apply,innerSL_apply_apply,he,flow_outer hc hb l
    (magnify_injective (p := (x,y)) hr hy) hd ht,real_inner_smul_left,
    real_inner_smul_left,flow_symm hc hb ht,hv t ht,real_inner_smul_right,
    real_inner_smul_left,← mul_assoc,← mul_assoc,hm]

theorem measure_agree (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hv : Eigen G Δ 3 v) (l : Fin n → Fin 2) (hy : Function.Injective y)
    (hr : 0 < r) (hd : ∀ i, 1 < radius (magnify r (x,y) i))
    (hs : 0 < s) (he : ∀ i, 1 < radius (magnify s (x,y) i)) :
    Multiple.Expansion.measure G Δ l s x y v = Multiple.Expansion.measure G Δ l r x y v := by
  rcases le_total r s with hrs | hsr
  · exact measure_increase hc hb hv l hy hr hd hrs
  exact (measure_increase hc hb hv l hy hs he hsr).symm

theorem has_scale (h : Function.Injective (Fin.cons x y)) :
    ∃ r : ℝ, 0 < r ∧ ∀ i, 1 < radius (magnify r (x,y) i) := by
  obtain ⟨r,hr,hd⟩ := chart_size (L := {(x,y)}) isCompact_singleton
    (by simpa only [Set.mem_singleton_iff,forall_eq] using h)
  exact ⟨r,hr,hd _ (Set.mem_singleton _)⟩

def evaluate (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (l : Fin n → Fin 2)
    (x : Point 2) (y : Config 2 n) : Space G Δ →L[ℝ] ℝ := by
  classical
  exact if h : Function.Injective (Fin.cons x y)
    then Multiple.Expansion.measure G Δ l (has_scale h).choose x y else 0

theorem evaluate_eq (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hv : Eigen G Δ 3 v) (l : Fin n → Fin 2) (h : Function.Injective (Fin.cons x y))
    (hr : 0 < r) (hd : ∀ i, 1 < radius (magnify r (x,y) i)) :
    evaluate G Δ l x y v = Multiple.Expansion.measure G Δ l r x y v := by
  rw [evaluate,dite_eq_left h]
  exact measure_agree hc hb hv l (Fin.cons_injective_iff.mp h).2 hr hd
    (has_scale h).choose_spec.1 (has_scale h).choose_spec.2

end Insertion.Radial.Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
