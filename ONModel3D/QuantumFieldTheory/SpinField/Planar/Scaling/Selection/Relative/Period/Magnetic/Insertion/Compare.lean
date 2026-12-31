module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Admissible
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Lines
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The soft finite part equals the unaveraged hard-hole derivative. The two cutoff radii may go to zero independently. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion


open Filter MeasureTheory Finset
open UniqueCFT.Rigidity.Profile (Vector Config place radialCut radialCut_cutoff radialCut_bound exterior)
open QFTInfra.Foundation (radius)
open Current.Multiple (norm_le_radius radius_le_norm)
open scoped Topology Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ε δ : ℝ}

variable [CompleteSpace E] {ι : Type} [Fintype ι] {x : ι → Vector} {d : ι → ℝ}
    {F α β : Vector → E} {y : ι → Fin 2 → Vector} {G : ι → Vector → E}
    {L : E →L[ℝ] E}

def smoothReading (L : E →L[ℝ] E) (x : ι → Vector) (y : ι → Fin 2 → Vector)
    (F : Vector → E) (G : ι → Vector → E) (ε : ℝ) :=
  (∫ z, soft x ε F z) - L (∑ i, ∫ z, soft (y i) ε (G i) z)

def spherical (L : E →L[ℝ] E) (x : ι → Vector) (y : ι → Fin 2 → Vector)
    (d : ι → ℝ) (F : Vector → E) (G : ι → Vector → E) (t : ℝ) :=
  (∫ z, hard x d t F z) - L (∑ i, ∫ z, hard (y i) (fun _ => d i) t (G i) z)

variable (hf : Admissible x d F α)
    (hg : ∀ i, Admissible (y i) (fun _ => d i) (G i) β)
    (hl : ∀ z, L (β z + β z) = α z)
include hf hg hl

theorem compare {a : ℝ → ℝ} (ha : Shrinks a) :
    Tendsto (fun t => spherical L x y d F G t - smoothReading L x y F G (a t))
      (𝓝[>] 0) (𝓝 0) := by
  have ht := tendsto_finsetSum univ fun i _ => compare_leg L ha hf (hg i) hl
  rw [sum_const_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hf.split ha,eventually_all.mpr (fun i => (hg i).split ha)] with t h₁ h₂
  rw [spherical,smoothReading,h₁.2]
  simp only [fun i => (h₂ i).2,sum_add_distrib,sum_sub_distrib,← map_sum,map_add]
  abel

theorem hard_limit {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) {A : E}
    (h : Value (fun n => smoothReading L x y F G (r^n)) A) :
    Tendsto (spherical L x y d F G) (𝓝[>] 0) (𝓝 A) := by
  apply h.limit
  intro N hn
  exact compare hf hg hl (a := fun t => r^(N t))
    ⟨(tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2).comp hn,
      Eventually.of_forall fun _ => pow_pos hr.1 _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion
end
