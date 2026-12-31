module

public import ONModel3D.StatisticalMechanics.Susceptibility.Common
public import ONModel3D.StatisticalMechanics.Susceptibility.Kernel.Lift

/-! At a summable temperature the limiting state has a strict cut.
One contraction factor then works on all sufficiently large even tori.
The exponent below uses the full maximal displacement in lattice units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Zero

open Filter PhaseDiagram PhaseDiagram.Threshold PhaseDiagram.Decay.Radial
open QuantumFieldTheory.SpinField.Critical

variable {N : ℕ+} {β : ℝ}

/-- A block estimate gives a pointwise exponential estimate, including distance zero.
The inequality θ ≤ exp (θ - 1) also covers a vanishing cut ratio. -/
private theorem exponential {θ u : ℝ} {R d : ℕ} (hp : 0 ≤ θ) (ht : θ < 1) (hR : 0 < R)
    (hu : u ≤ 1) (h : ∀ m : ℕ, m * R < d → u ≤ θ ^ m) :
    u ≤ Real.exp (1 - θ) * Real.exp (-((1 - θ) / (R : ℝ) * d)) := by
  let m := (d - 1) / R
  have hm : u ≤ θ ^ m := by
    by_cases hd : d = 0
    · simpa [m,hd] using hu
    · exact h m ((Nat.div_mul_le_self _ _).trans_lt (by omega))
  have hd : d ≤ R * (m + 1) := by
    have h1 : d - 1 < R * (m + 1) := Nat.lt_mul_div_succ (d - 1) hR
    omega
  have hR' : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have hd' : (d : ℝ) / R ≤ (m : ℝ) + 1 := by
    rw [div_le_iff₀' hR']
    exact_mod_cast hd
  have hθ : θ ≤ Real.exp (θ - 1) := by linarith only [Real.add_one_le_exp (θ - 1)]
  refine hm.trans ((pow_le_pow_left₀ hp hθ m).trans ?_)
  rw [← Real.exp_natCast_mul,← Real.exp_add,Real.exp_le_exp,div_mul_eq_mul_div,
    mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left hd' (sub_nonneg.mpr ht.le)]

/-- A finite cut in the isotropic state controls the genuine periodic dot product.
The divergence hypothesis is used only at the given inverse temperature. -/
theorem dot (hN : 2 ≤ N.val) (hβ : 0 < β) (hs : β ∉ divergenceSet N) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z : Site, ∀ᶠ L : Side in atTop,
      spinTwoPoint (torusState N β (project L)) z ≤ C * Real.exp (-(c * (rad z : ℝ))) := by
  have hsum : Summable (spinTwoPoint (isotropicState N β)) := by
    obtain ⟨ht,hg,_⟩ := isotropicState_spec N β
    exact of_not_not fun hn => hs ⟨hβ,_,ht,hg,hn⟩
  obtain ⟨_,_,hij⟩ := distinct_axes hN
  have hu := periodic_limit hN hβ (a := id) tendsto_const_nhds Kernel.tendsto_side
  obtain ⟨r,θ,hp,ht,_,hcut⟩ := stable_cut hij hβ (a := id) tendsto_const_nhds
    Kernel.tendsto_side hu (isotropic_bound hN hβ).nonneg hsum
  refine ⟨(1 - θ) / ((r+1 : ℕ) : ℝ), Real.exp (1 - θ),
    div_pos (sub_pos.mpr ht) (by positivity),Real.exp_pos _,fun z => ?_⟩
  filter_upwards [hcut,Kernel.eventually_injOn (box (rad z))] with L hL hinj
  refine exponential hp ht (Nat.succ_pos r)
    ((le_abs_self _).trans (abs_spinTwoPoint_le_one _ _)) fun m hm => ?_
  rw [pair_eq]
  refine hL m _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩)
  intro hz
  obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hz
  have hw' := mem_box_iff.mp hw
  have hwz : w = z := hinj (mem_box_iff.mpr (hw'.trans hm.le)) (mem_box_iff.mpr le_rfl) he
  exact hm.not_ge (hwz ▸ hw')

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Zero
end
