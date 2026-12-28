module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Power.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Power.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Power.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Mirror

/-! # Geometric decay by successive separating walls -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Power


open StatisticalMechanics PhaseDiagram

variable {b s r R : ℕ} {c : Site} {Ω S T : Finset Site} {σ : ℝ}

theorem shell_norm {x : Site} (hx : x ∈ shell c r) : ‖x-c‖ = (r:ℝ) :=
  wall_norm (mem_move_iff.mp hx)

theorem wire_series_of_gap (hs : s < r)
    (hS : ∀ x ∈ S, ‖x-c‖ ≤ (s:ℝ)) (hT : ∀ x ∈ T, (r:ℝ) < ‖x-c‖) :
    wire Ω S T ≤ wire Ω S (T ∪ shell c r) * wire Ω (S ∪ shell c r) T := by
  refine wire_series (by omega : 1 ≤ r) ?_ ?_
  · intro x hx
    rw [mem_move_iff,Critical.mem_box_norm]
    exact (hS x hx).trans (Nat.cast_le.mpr (by omega))
  · exact Finset.disjoint_left.mpr fun x hx hy =>
      (hT x hy).not_ge (Critical.mem_box_norm.mp (mem_move_iff.mp hx))

theorem iterate (hb : 16 ≤ b) (h : Step b) (hs : 1 ≤ s)
    (hS : ∀ x ∈ S, ‖x-c‖ ≤ (s:ℝ)) (hT : ∀ x ∈ T, (R:ℝ) ≤ ‖x-c‖)
    (n : ℕ) (hR : b^n * s < R) : wire Ω S T ≤ cost b ^ n := by
  induction n generalizing s S with
  | zero => simpa using wire_le_one Ω S T
  | succ n ih =>
    rw [pow_succ, Nat.mul_assoc] at hR
    have h1 : 1 ≤ b := by omega
    have hr : s < b*s := lt_mul_of_one_lt_left (by omega : 0 < s) (by omega)
    have he : b*s < R := (Nat.le_mul_of_pos_left _ (pow_pos h1 n)).trans_lt hR
    have hu (x : Site) (hx : x ∈ T) : ((b*s : ℕ):ℝ) < ‖x-c‖ :=
      (Nat.cast_lt.mpr he).trans_le (hT x hx)

    have h1 : wire Ω S (T ∪ shell c (b*s)) ≤ cost b := by
      refine h s hs c Ω S _ hS ?_
      intro x hx
      rcases Finset.mem_union.mp hx with ht | hw
      · exact (hu x ht).le
      · exact (shell_norm hw).ge
    have h2 : wire Ω (S ∪ shell c (b*s)) T ≤ cost b ^ n := by
      refine ih (by omega : 1 ≤ b*s) ?_ hR
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact (hS x hx).trans (Nat.cast_le.mpr hr.le)
      · exact (shell_norm hx).le
    rw [pow_succ']
    exact (wire_series_of_gap hr hS hu).trans
      (mul_le_mul h1 h2 (wire_nonneg _ _ _) (cost_nonneg _))

/-- The shell induction leaves all other parameters unchanged. -/
def Decay (b : ℕ) (σ : ℝ) : Prop :=
  ∀ s R : ℕ, 1 ≤ s → b*s ≤ R → ∀ c : Site, ∀ Ω S T : Finset Site,
    (∀ x ∈ S, ‖x-c‖ ≤ (s:ℝ)) → (∀ x ∈ T, (R:ℝ) ≤ ‖x-c‖) →
      wire Ω S T ≤ 1/8 ∧ wire Ω S T ≤ (2*b:ℝ) * ((s:ℝ)/R)^σ

theorem decay (h : SmallCross) :
    ∃ b : ℕ, 16 ≤ b ∧ ∃ σ : ℝ, 1/2 < σ ∧ Decay b σ := by
  obtain ⟨b,hb,hstep⟩ := step h
  obtain ⟨σ,hσ,hpow⟩ := exists_exponent (by omega : 2 ≤ b)
  refine ⟨b,hb,σ,hσ,?_⟩
  intro s R hs hR c Ω S T hS hT
  obtain ⟨n,hn,hn'⟩ := hpow s R hs hR
  exact ⟨(hstep s hs c Ω S T hS (fun x hx =>
    (Nat.cast_le.mpr hR).trans (hT x hx))).trans (cost_small hb),
    (iterate hb hstep hs hS hT n hn).trans hn'⟩

theorem Decay.one (h : Decay b σ) (hb : 16 ≤ b) : PowerOne σ (4*(2*b)) b := by
  intro s R hs hR c Ω S T hS hT
  have hr : b*s ≤ R := by exact_mod_cast hR
  have hr' : s < R := (lt_mul_of_one_lt_left (by omega : 0 < s) (by omega : 1 < b)).trans_le hr
  obtain ⟨hu,hv⟩ := h s R hs hr c Ω S T hS hT
  rw [mul_assoc]
  exact cross_of_wire (near_disjoint hr' hS hT) hu hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Power
end
