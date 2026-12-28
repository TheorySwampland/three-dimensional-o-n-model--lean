module

public import ONModel3D.StatisticalMechanics.Cylinder.High.Arc
public import ONModel3D.StatisticalMechanics.Cylinder.High.Small
import Mathlib.Tactic

/-! The symmetric transfer with the in-plane energy and source shared between its endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N L b d : ℕ+} {β ρ m δ h ε : ℝ}

open Stiffness.Markov (spins)
open LeeYang (partition prior)
open FixedCenter.Large.Cylinder (power square Hermitian)

variable {r : ℕ}

abbrev Slice (N b d : ℕ+) := Surface b d → Spin N

abbrev law (N b d : ℕ+) := prior (Surface b d) N

def inside (β h : ℝ) (s : Slice N b d) :=
  ∑ x, (β * (⟪(s x).val, (s (x+(1,0))).val⟫_ℝ + ⟪(s x).val, (s (x+(0,1))).val⟫_ℝ)
    + h * (s x).val 0)

def vertical (s t : Slice N b d) := ∑ x, ⟪(s x).val, (t x).val⟫_ℝ

def step (N b d : ℕ+) (β h : ℝ) : C(Slice N b d × Slice N b d, ℝ) :=
  ⟨fun z => Real.exp ((inside β h z.1 + inside β h z.2)/2 + β * vertical z.1 z.2), by
    unfold inside vertical
    fun_prop⟩

theorem step_pos (N b d : ℕ+) (β h : ℝ) (z : Slice N b d × Slice N b d) :
    0 < step N b d β h z := Real.exp_pos _

theorem step_symm (N b d : ℕ+) (β h : ℝ) : Hermitian (step N b d β h) := by
  intro s t
  have he : vertical t s = vertical s t :=
    Finset.sum_congr rfl fun _ _ => real_inner_comm _ _
  simp only [step, ContinuousMap.coe_mk, he, add_comm (inside β h t), RCLike.conj_to_real]

def half (N L b d : ℕ+) (β h : ℝ) :=
  power (law N b d) (step N b d β h) (L.val/2-1)

theorem half_pos (N L b d : ℕ+) (β h : ℝ) (z : Slice N b d × Slice N b d) :
    0 < half N L b d β h z :=
  power_pos _ (step_pos _ _ _ _ _) _ _

theorem half_symm (N L b d : ℕ+) (β h : ℝ) : Hermitian (half N L b d β h) :=
  (step_symm N b d β h).comp_power _

def rows (σ : Torus L b d → Spin N) (i : Fin L.val) : Slice N b d :=
  fun x => σ (ZMod.finEquiv L.val i, x)

def atLayer (t : ZMod L.val) (σ : Torus L b d → Spin N) : Slice N b d :=
  fun x => σ (t,x)

def read (σ : Torus L b d → Spin N) : Slice N b d × Slice N b d :=
  (atLayer 0 σ, atLayer (antipode L) σ)

theorem continuous_read (N L b d : ℕ+) :
    Continuous (read (N:=N) (L:=L) (b:=b) (d:=d)) :=
  (continuous_pi fun x => continuous_apply (0,x)).prodMk
    (continuous_pi fun x => continuous_apply (antipode L,x))

def energy (N L b d : ℕ+) (β h : ℝ) :=
  spins (J β (box L b d)) (field N L b d h)

def Z (N L b d : ℕ+) (β h : ℝ) := partition (energy N L b d β h)

theorem Z_pos (N L b d : ℕ+) (β h : ℝ) : 0 < Z N L b d β h :=
  LeeYang.partition_pos (Stiffness.Markov.continuous_spins _ _)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High
end
