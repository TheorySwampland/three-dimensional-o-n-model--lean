module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Clearance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Fee
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The bottom leg of a contact chain fits in the innermost hole. Inserting it or replacing it by a template uses a uniform budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open Real (exp log)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Volume (unitVolume unitVolume_pos)
open Filter
open scoped Classical

variable {A B C D E K L M R r d a c ε : ℝ} {k l m n i j : ℕ} {q s : Sphere}
    {u v w : Family}
variable {κ : Type} {F : Frame κ} {b : Fin F.ends.count} {z : Fin w.1}
variable {N : Tuning κ}
open scoped Topology

variable {d₀ : Fin 2}

def leafAt (F : Frame κ) (N : Tuning κ) (s : Sphere) (d₀ : Fin 2) : Family :=
  leaf (resize (F.finer N.soft) s,d₀)

theorem leaf_proper (N : Tuning κ) (hs : ∃ p : ℤ, s.2.val = F.period^p) (d₀ : Fin 2) :
    Proper F (leafAt F N s d₀) := by
  obtain ⟨p,hp⟩ := power_mul (finer_power F N.soft) hs
  exact ⟨fun i j hij => False.elim (hij (Subsingleton.elim (α := Fin 1) i j)),
    fun _ => Slot.tuned_of_power F hp⟩

theorem leaf_cluster (F : Frame κ) (N : Tuning κ) (s : Sphere) (d₀ : Fin 2) :
    Cluster F.ratio.val 1 1 (F.finer N.soft).val s (leafAt F N s d₀) := by
  have ht : (F.finer N.soft).val ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ F.period_gt.le)
  refine ⟨le_rfl,(F.finer N.soft).property,ht,Finset.sum_eq_zero (fun _ _ => rfl),le_rfl,
    fun _ => ?_,fun _ => le_rfl,fun _ => mul_le_mul_of_nonneg_right ht s.2.property.le⟩
  rw [one_mul]
  exact (radial_zero s.1).le.trans s.2.property.le

theorem Margins.soft_lt (h : Margins F N) (hf : Fit F) :
    F.protect^2 < F.period^N.soft := by
  have ha := (of_fit hf).pos
  have hm := calc
    32 * F.protect * (32*F.protect) ≤ 32 * F.protect * F.period^N.hollow :=
      mul_le_mul_of_nonneg_left h.shell (by positivity)
    _ ≤ 32 * F.protect * F.ratio.val * F.period^N.hollow :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) F.ratio_ge)
        (pow_pos F.period_pos _).le
    _ ≤ F.period^N.soft := h.soft
  linarith only [hm,sq_pos_of_pos ha]

theorem Margins.leaf_inside (h : Margins F N) (hf : Fit F)
    (s : Sphere) (d₀ : Fin 2) (i : Fin (leafAt F N s d₀).1) :
    Inside F.protect F.ratio.val s ((leafAt F N s d₀).2 i) := by
  change radius (s.1-s.1) + F.protect*((F.period^N.soft)⁻¹*s.2.val) < s.2.val / F.protect
  rw [radial_zero,zero_add]
  have ha := (of_fit hf).pos
  have hb := F.period_pos
  have hs : 0 < s.2.val := s.2.property
  field_simp
  exact h.soft_lt hf

theorem Ample.husk_price (h : Ample F N K) (w : Family) (q : Sphere) (d₀ : Fin 2) (n : ℕ) :
    Charge F K (F.puff n) (F.husk N ((w,q,d₀),n)) (pad w q) := by
  have hl := (line_in F.ratio_ge q n).chain_in (leaf_cluster F N _ d₀) w
  simp only [Frame.husk,h.margins.core_eq]
  exact charge ((hl.internal F.ratio_ge F.cost_pos (F.puff_le n) zero_le_one).mono
    F.ratio.property F.cost_pos h.bounds.husk)

theorem Ample.stem_price (h : Ample F N K) (hf : Fit F)
    (w : Family) (q : Sphere) (d₀ : Fin 2) (i : Fin F.ends.count) (n : ℕ) :
    Charge F K (F.puff n) (F.stem N i ((w,q,d₀),n)) (pad w q) := by
  have hl := (fits_inner hf i).arm hf (inner_size F i) w q n
  simp only [Frame.stem,h.margins.core_eq]
  exact charge ((hl.internal F.ratio_ge F.cost_pos (F.puff_le n) zero_le_one).mono
    F.ratio.property F.cost_pos h.bounds.stem)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
