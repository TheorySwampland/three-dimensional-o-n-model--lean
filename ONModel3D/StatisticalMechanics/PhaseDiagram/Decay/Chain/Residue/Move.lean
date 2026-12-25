module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Residue.Near
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Residue.Radial

/-! A sampled well carried along by a motion of the lattice is close to the well sampled at
the new centre. The difference has small total weight, uniformly in the motion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Metric Set
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {ε : ℝ} {p q : Space} {L L' R : ℕ}

/-- Outside the box the window vanishes. -/
theorem sample_eq (hR : 1 ≤ R) {f : Space → ℝ} (h : tsupport f ⊆ ball 0 L) (x : Site) :
    sample R L f x = f (point R x) / (R:ℝ)^3 := by
  rw [sample_apply]
  split_ifs with hx
  · rfl
  · have hR' : (0:ℝ) < R := by exact_mod_cast hR
    have h0 : f (point R x) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun hs => hx ?_
      rw [Pressure.box_mem_iff]
      intro l
      have h2 := (Tensor.abs_apply_le (point R x) l).trans (mem_ball_zero_iff.mp (h hs)).le
      rw [Tensor.point_apply,abs_div,Nat.abs_cast,div_le_iff₀ hR',abs_le] at h2
      exact ⟨by exact_mod_cast h2.1,by exact_mod_cast h2.2⟩
    rw [h0,zero_div]

theorem well_ball (hε : 0 < ε) (hL : ‖p‖ + 2 * ε < L) :
    tsupport (fun x => well ε (x - p)) ⊆ ball 0 L := (well_regular (s := true) hε hL).2.2

/-- The motion `e` carries distances to `p` into distances to `q` up to `O(1/R)`. -/
def Carries (R : ℕ) (e : Equiv.Perm Site) (p q : Space) : Prop :=
  ∀ x, |‖point R (e x) - q‖ - ‖point R x - p‖| ≤ 4 / R

theorem carried_near (hε : 0 < ε)
    {e : Equiv.Perm Site} (he : Carries R e p q) {x : Site}
    (hx : x ∈ ((sample R L fun x => well ε (x - p)).mapDomain e).support) :
    ε - 4 / R ≤ ‖point R x - q‖ ∧ ‖point R x - q‖ ≤ 3 / 2 * ε + 4 / R := by
  classical
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hx)
  have h1 := well_region hε p (sample_support hy).2
  have h2 := abs_le.mp (he y)
  exact ⟨by linarith [h1.1,h2.1],by linarith [h1.2,h2.2]⟩

theorem window_move (hε : 0 < ε) (L L' : ℕ) {η : ℝ} (hη : 0 < η) : ∀ᶠ R : ℕ in atTop,
    ∀ (p q : Space) (e : Equiv.Perm Site) (s : Bool), ‖p‖ + 2 * ε < L → ‖q‖ + 2 * ε < L' →
      Carries R e p q → (Atom.wave s ((sample R L fun x => well ε (x - p)).mapDomain e -
        sample R L' fun x => well ε (x - q))).weight ≤ η := by
  obtain ⟨κ,hκ,hm⟩ := well_modulus hε (by positivity : 0 < η / (27 * (L':ℝ) ^ 3 + 1))
  have hev : ∀ᶠ R : ℕ in atTop, max (4 / κ) (16 / ε) ≤ (R:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hev,eventually_ge_atTop 1] with R h1 hR p q e s hp hq he
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have h2 : 4 / (R:ℝ) ≤ κ := by
    rw [div_le_iff₀ hR']
    have := (le_max_left _ _).trans h1
    rw [div_le_iff₀ hκ] at this
    linarith
  have h3 : 4 / (R:ℝ) ≤ ε / 4 := by
    rw [div_le_iff₀ hR']
    have := (le_max_right _ _).trans h1
    rw [div_le_iff₀ hε] at this
    linarith
  have hL' : 1 ≤ L' := by
    have : (0:ℝ) < L' := lt_of_le_of_lt (by positivity) hq
    exact_mod_cast this
  let w := (sample R L fun x => well ε (x - p)).mapDomain e
  let w' := sample R L' fun x => well ε (x - q)
  have h4 (x : Site) : |(w - w') x| ≤ η / (27 * (L':ℝ) ^ 3 + 1) / (R:ℝ) ^ 3 := by
    have h5 : w x = well ε (point R (e.symm x) - p) / (R:ℝ) ^ 3 := by
      have h6 : w x = sample R L (fun x => well ε (x - p)) (e.symm x) := Finsupp.mapDomain_equiv_apply _ _
      exact h6.trans (sample_eq hR (well_ball hε hp) _)
    rw [Finsupp.sub_apply,h5,sample_eq hR (well_ball hε hq),← sub_div,abs_div,
      abs_of_pos (pow_pos hR' 3)]
    gcongr
    refine hm _ _ ?_
    have h6 := he (e.symm x)
    rw [e.apply_symm_apply,abs_sub_comm] at h6
    exact h6.trans h2
  have h5 : (w - w').support ⊆ box (L' * R) := by
    intro x hx
    have h6 : ‖point R x - q‖ ≤ 2 * ε := by
      rcases Finset.mem_union.mp (Finsupp.support_sub hx) with h7 | h7
      · linarith [(carried_near hε he h7).2]
      · linarith [(well_region hε q (sample_support h7).2).2]
    rw [Pressure.box_mem_iff]
    intro l
    have h7 : |point R x l| ≤ L' := by
      have := norm_le_norm_sub_add (point R x) q
      exact (Tensor.abs_apply_le _ l).trans (by linarith)
    rw [Tensor.point_apply,abs_div,Nat.abs_cast,div_le_iff₀ hR',abs_le] at h7
    exact ⟨by exact_mod_cast h7.1,by exact_mod_cast h7.2⟩
  calc (Atom.wave s (w - w')).weight = ∑ x ∈ (w - w').support, |(w - w') x| := rfl
    _ ≤ ∑ x ∈ box (L' * R), |(w - w') x| :=
        Finset.sum_le_sum_of_subset_of_nonneg h5 fun _ _ _ => abs_nonneg _
    _ ≤ (box (L' * R)).card * (η / (27 * (L':ℝ) ^ 3 + 1) / (R:ℝ) ^ 3) := by
        rw [← nsmul_eq_mul]
        exact Finset.sum_le_card_nsmul _ _ _ fun x _ => h4 x
    _ ≤ 27 * L' ^ 3 * R ^ 3 * (η / (27 * (L':ℝ) ^ 3 + 1) / (R:ℝ) ^ 3) := by
        gcongr
        exact Tensor.card_box_le hL' hR
    _ = η * (27 * L' ^ 3 / (27 * (L':ℝ) ^ 3 + 1)) := by field_simp
    _ ≤ η := mul_le_of_le_one_right hη.le ((div_le_one (by positivity)).mpr (by linarith))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
