module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Carry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Gradient
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The inner logarithmic integral of a large box is a sum over cells.
Cells in the middle give translates of one limit vector, and cells near
the boundary carry almost no difference at a central letter. The bounds
in this file may depend on the width of the cells. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Filter Finset Function MeasureTheory StatisticalMechanics NonGaussian Reference
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open Meet.Reading (Hilbert)
open Meet.Restart
open Meet.Restart.Layer (translate)
open Stress.Fixed.Construction.Mesh.Root (Block.index Block.mem_region)
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor)
open Spin (joint)
open Real (exp)
open scoped Classical ENNReal Topology
local notation "Ω" => SpinConfiguration 2

section
variable {A : Type} [Fintype A] {L : ℕ}

theorem cells_box (n : ℕ) : cells (fun _ => -(n:ℤ)) (fun _ => (n:ℤ)) = box n := by
  ext u
  rw [mem_cells,box_mem_iff]

theorem load_cells (P : Sensor A 0 L) (n : ℕ) (x : Site → A) (σ : Ω) :
    load P x (box n) σ = ∑ v ∈ box n, cut P x v (fun _ => (n:ℤ)) σ := by
  have h := corners_sum n (fun u => load P x (cells u fun _ => (n:ℤ)) σ) fun u hu => by
    obtain ⟨j,hj⟩ := hu
    have he : cells u (fun _ => (n:ℤ)) = ∅ := by
      refine eq_empty_of_forall_notMem fun w hw => ?_
      have := mem_cells.mp hw j
      omega
    rw [he,load_empty]
  rw [cells_box] at h
  exact h.symm

end

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L : ℕ} {ν : ProbabilityMeasure Ω} {p : Letters A} {P : Sensor A 0 L} {κ δ : ℝ}

theorem vector_extent (h : Reported ν p P κ δ) {N : ℕ} {F : (Site → A) → Ω → ℝ} (hF : Local N F) :
    ‖h.vector F‖ ≤ extent P ν 2 F := by
  obtain ⟨_,h₂⟩ := h.vector_moment hF two_pos
  rw [← extent_power hF two_pos] at h₂
  have h₃ := (pow_le_pow_iff_left₀ lpNorm_nonneg extent_nonneg two_ne_zero).mp h₂
  rwa [← toReal_eLpNorm] at h₃

omit [Nonempty A] in
theorem localize_norm (h : Reported ν p P κ δ) (S : Finset Site) (X : Hilbert p) :
    ‖(Hilbert.sample p h.entries_pos).localize S X‖ ≤ ‖X‖ := by
  have hh := (lp_localize h.entries_pos (k := 2) one_le_two S (X := X) (a := ‖X‖)
    ⟨Lp.memLp X,(toReal_eLpNorm).symm.le⟩).2
  rwa [← toReal_eLpNorm] at hh

theorem moment_carry (hν : IsFreeBoundaryState betaChi ν) (h : Reported ν p P κ δ) {N : ℕ}
    {F : (Site → A) → Ω → ℝ} (hF : Local N F) (v : Site) (k : ℕ) :
    (∫ q, |lift (carry L v F) q|^k ∂joint (reader P) ν) =
      ∫ q, |lift F q|^k ∂joint (reader P) ν := by
  have ht := h.joint_shift hν v
  obtain ⟨B,hB⟩ := hF.test
  have hm : AEStronglyMeasurable (fun q => |lift F q|^k) ((joint (reader P) ν).map
      fun q : Ω × (Site → A) => (StatisticalMechanics.shift
        (Stress.Fixed.Construction.Mesh.Root.Block.center 0 L v) q.1,Reference.shift v q.2)) :=
    (hB.1.abs.pow_const k).aestronglyMeasurable
  have h₁ := integral_map ht.measurable.aemeasurable hm
  rw [ht.map_eq] at h₁
  exact h₁.symm

/-- One bound for the fourth moments of all combinations of one cell. -/
theorem moment_rung (hν : IsFreeBoundaryState betaChi ν) : ∃ δ₀ > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L : ℕ} {p : Letters A} {P : Sensor A 0 L} {κ δ : ℝ} (_ : Reported ν p P κ δ), δ ≤ δ₀ →
    ∃ M, 1 ≤ M ∧ ∀ R : ℕ, 1 ≤ R →
      (∫ q, |lift (fun x => cut P x 0 fun _ => (R:ℤ)) q|^4 ∂joint (reader P) ν) ≤ M := by
  obtain ⟨δ₀,hδ₀,hl⟩ := ladder hν
  refine ⟨δ₀,hδ₀,?_⟩
  intro A _ _ _ _ L p P κ δ h hδ
  obtain ⟨C,hC,d,hd,hx⟩ := hl 4 (by norm_num) κ h.positive h.one
  let H (R : ℕ) := fun x : Site → A => cut P x 0 fun _ => (R:ℤ)
  let a := extent P ν 4 (H 1)
  have hloc (R : ℕ) : Local R (H R) := local_cut h.positive h.floor h.one fun j => ⟨by simp,le_rfl⟩
  refine ⟨max 1 ((C+a)^4),le_max_left _ _,fun R hR => ?_⟩
  have h₁ := hx h hδ 0 (R:ℤ) 1 R le_rfl hR
  rw [cap_full (fun j => by simp),cap_free (fun j => by simpa using hR)] at h₁
  have hc : (fun j : Fin 3 => (0:Site) j + ((1:ℕ):ℤ)) = fun _ => ((1:ℕ):ℤ) := funext fun j => by simp
  rw [hc] at h₁
  have h₂ : extent P ν 4 (H R) ≤ C+a := by
    have h₃ := extent_add (P := P) (ν := ν) (G := H 1) ((hloc R).sub ((hloc 1).mono hR))
      (show 1 ≤ 4 by norm_num)
    simp only [sub_add_cancel] at h₃
    refine h₃.trans (add_le_add (h₁.trans ?_) le_rfl)
    exact mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr (by
      push_cast
      linarith only [hd]))
  rw [← extent_power (hloc R) (by norm_num : 0 < 4)]
  exact (pow_le_pow_left₀ extent_nonneg h₂ 4).trans (le_max_right _ _)

/-- A central vector is close to its projection to a large box. -/
theorem vector_near (hν : IsFreeBoundaryState betaChi ν) : ∃ δ₀ > (0:ℝ), ∃ C > (0:ℝ), ∃ c > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L m n : ℕ} {p : Letters A} {P : Sensor A 0 L} {κ δ M : ℝ} {H : (Site → A) → Ω → ℝ}
    (h : Reported ν p P κ δ), δ ≤ δ₀ → Centered L m H → 1 ≤ M →
    (∫ q, |lift H q|^4 ∂joint (reader P) ν) ≤ M → 2*m+32 ≤ n →
    ‖h.vector H - (Hilbert.sample p h.entries_pos).localize (box n) (h.vector H)‖ ≤
      C*M*exp (-(c*n)) := by
  obtain ⟨δ₀,hδ₀,ht⟩ := vector_tail hν
  obtain ⟨C,hC,c,hc,hx⟩ := ht 1 one_pos
  refine ⟨δ₀,hδ₀,C,hC,c,hc,?_⟩
  intro A _ _ _ _ L m n p P κ δ M H h hδ hH hM hm hn
  have hl := (full_localize h.entries_pos (h.vector H)).sub_const
    ((Hilbert.sample p h.entries_pos).localize (box n) (h.vector H))
  refine le_of_tendsto hl.norm ?_
  filter_upwards [eventually_ge_atTop n] with N hN
  have h₁ := hx h hδ hH hM hm hn hN
  rw [← toReal_eLpNorm] at h₁
  exact h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
