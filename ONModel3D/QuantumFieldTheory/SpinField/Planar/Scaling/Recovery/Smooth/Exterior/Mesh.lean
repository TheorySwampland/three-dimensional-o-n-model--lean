module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
import ONModel3D.StatisticalMechanics.Stiffness.Twist.Shell

/-!
# Exterior covariance in physical coordinates

Round the inner radius down and the outer radius up. The lattice
norm takes integer values, so the entire inner record is retained
and the ratio of the two radii does not increase.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior

open Critical NonGaussian Scaling MeasureTheory ProbabilityTheory Filter QFTInfra.Foundation
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {r s : ℝ} {a : Spacing}

def core (r : ℝ) : Set (Point 2) := {x | ‖x‖ ≤ r}
def outside (s : ℝ) : Set (Point 2) := {x | s ≤ ‖x‖}

theorem core_box (a : Spacing) (r : ℝ) :
    location a ⁻¹' core r ⊆ (box ⌊r/a.val⌋₊ : Set Site) := by
  intro x hx
  have h := (le_div_iff₀' a.property).mpr ((norm_sample_site a x).symm.trans_le hx)
  obtain ⟨n,hn⟩ := StatisticalMechanics.Stiffness.Twist.norm_eq_natCast x
  rw [hn] at h
  exact mem_box_norm.mpr (hn.trans_le (Nat.cast_le.mpr (Nat.le_floor h)))

theorem outside_box (a : Spacing) (hs : 0 < s) :
    location a ⁻¹' outside s ⊆ (box (⌈s/a.val⌉₊-1) : Set Site)ᶜ := by
  intro x hx hh
  have h : s / a.val ≤ ‖x‖ := (div_le_iff₀' a.property).mpr
    (le_trans hx (norm_sample_site a x).le)
  have he := Nat.ceil_le.mpr (h.trans (mem_box_norm.mp hh))
  have hp := Nat.ceil_pos.mpr (div_pos hs a.property)
  omega

private theorem radii (a : Spacing) (hr : 0 < r) (hs : 2*r ≤ s) :
    2 * ⌊r/a.val⌋₊ ≤ ⌈s/a.val⌉₊ ∧
    (⌊r/a.val⌋₊:ℝ) / ⌈s/a.val⌉₊ ≤ r / s := by
  have ha : 0 < a.val := a.property
  have hs' : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hn := Nat.floor_le (div_pos hr ha).le
  have hm := Nat.le_ceil (s/a.val)
  constructor
  · have h : (2:ℝ) * ⌊r/a.val⌋₊ ≤ ⌈s/a.val⌉₊ := by
      refine (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 2)).trans ?_
      rw [← mul_div_assoc]
      exact (div_le_div_of_nonneg_right hs ha.le).trans hm
    exact_mod_cast h
  calc
    _ ≤ (r/a.val)/(s/a.val) := by gcongr
    _ = _ := by field_simp

theorem radius_large (hr : 0 < r) :
    Tendsto (fun a : Spacing => ⌊r/a.val⌋₊) atBot atTop := by
  have hu : Tendsto (fun a : Spacing => a.val) atBot (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_spacing_zero,.of_forall fun a => a.property⟩
  simp only [div_eq_mul_inv]
  exact tendsto_nat_floor_atTop.comp ((tendsto_inv_nhdsGT_zero.comp hu).const_mul_atTop hr)

theorem mesh (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ r s : ℝ, 0 < r → 2*r ≤ s → ∀ᶠ a : Spacing in atBot,
      ∀ S : LatticeFamily, IsRawField S → ∀ (z : Spacing → Spacing)
      (X Y : Field 2 → ℝ) (M N : ℝ), Measurable[information (core r)] X →
      Measurable[information (outside s)] Y → (∀ ω, |X ω| ≤ M) → (∀ ω, |Y ω| ≤ N) →
        Pair (law ν S z a).toMeasure X Y M N (C * Real.sqrt (r / s)) := by
  obtain ⟨C,hC,hc⟩ := lattice hν ht
  refine ⟨C,hC,?_⟩
  intro r s hr hs
  filter_upwards [(radius_large hr).eventually hc] with a ha S hS z X Y M N hX hY hM hN
  have hs' : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hf := (lattice_scaled hS z a).1
  have hu := hX.mono (information_le _) le_rfl
  have hv := hY.mono (information_le _) le_rfl
  have h := radii a hr hs
  have hb := ha _ h.1 _ _ M N (hu.comp hf) (hv.comp hf)
    ((local_lattice hS z a hX).mono (core_box a r))
    ((local_lattice hS z a hY).mono (outside_box a hs')) (fun _ => hM _) (fun _ => hN _)
  have hm := (abs_nonneg _).trans (hM 0)
  have hn := (abs_nonneg _).trans (hN 0)
  rw [Pair,law,ProbabilityMeasure.toMeasure_map,
    covariance_map hu.aestronglyMeasurable hv.aestronglyMeasurable hf.aemeasurable,
    integral_map hf.aemeasurable (hv.pow_const 2).aestronglyMeasurable]
  exact hb.mono hm hn (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h.2) hC.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior
end
