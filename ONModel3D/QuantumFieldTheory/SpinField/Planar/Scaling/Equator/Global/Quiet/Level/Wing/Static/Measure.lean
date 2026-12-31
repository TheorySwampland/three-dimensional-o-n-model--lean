module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Cut.Source
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Slit.Branch
import UniqueCFT.Conformal.WordVacuum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! At the vacuum the identity operator is a preparation at every
scale. The regional estimate therefore prices every transverse
chart without a restriction on the size of its disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing.Static

open Real Set Metric Filter
open Loop.Time
open Strong (DualAt)
open Strong.Edge (Measures Regional)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {τ : ℕ → ℝ} {V : Filter Light.Index}

local notation "𝓜" => planeNet G.net

theorem prepared (M : VonNeumannAlgebra H) (hΩ : ‖G.vacuum‖ = 1) :
    Read.SlitPrepared M G.vacuum G.vacuum 1 := by
  let : Nontrivial H := ⟨G.vacuum,0,fun he => by simp [he] at hΩ⟩
  refine ⟨le_rfl,fun s _ => ⟨1,M.commutant.one_mem,?_,?_⟩⟩
  · rw [norm_one]
    linarith only [add_one_le_exp (2*s^16),show 0 ≤ s^16 by positivity]
  simp

def Free (G : Ground H) (C : ℝ) : Prop :=
  ∀ K b : ℝ, Measures G.vacuum (planeNet G.net) K b (1/100000) 2 C

variable [TopologicalSpace.SeparableSpace H]

theorem free (q : Lower.Source G τ V) (h : Regional G) : ∃ C : ℝ, 0 < C ∧ Free G C := by
  let : Nontrivial H := ⟨G.vacuum,0,fun he => by have ht := q.unit; simp [he] at ht⟩
  obtain ⟨B,hB,hh⟩ := h (1/100000) (by norm_num) 2
  have hp := zero_lt_one.trans_le hB
  refine ⟨1500*(B*1^3),by positivity,?_⟩
  intro K b N c d Y _ _ hg ho hy hd
  obtain ⟨g⟩ := hg
  obtain ⟨r,hr,he⟩ := Pivot.Collar.dual_ball q c
    (show 0 < 4*d by linarith only [g.size])
  have hi : DualAt 𝓜 (ball c r) := by
    change (𝓜 (Strong.Opening.exterior (ball c r))).commutant = _
    rw [← he,VonNeumannAlgebra.commutant_commutant]
  have hs := hh N c d g Y (ball c r) ho hy hd isOpen_ball hi
    (ball_subset_ball (by linarith only [g.size,hr.1]))
  exact hs.charge (prepared _ q.unit) q.unit

omit [TopologicalSpace.SeparableSpace H] in
theorem uniform {C : ℝ} (h : Free G C) : Pivot.Uniform G.vacuum 𝓜 C := by
  intro N c d Y g _ hx hs _ ho hy hd
  exact h 1 1 (hx.trans (by norm_num)) (by simpa using hs) ⟨g⟩ ho hy hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing.Static
end
