module

public import ONModel3D.StatisticalMechanics.Prism.Edge

/-! Likelihood ratios along a finite column after inserting one extra row
on the left, ising-ii/prism/bridge.md, lines 42–52. At the central bond
they are precisely the two endpoint tilts of the odd-length law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Transfer

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
  [OpensMeasurableSpace X] [SecondCountableTopology X] [T2Space X]
variable (A : Transfer X)

def gain (i j : ℕ) : C(X,ℝ) :=
  ⟨fun x => (A.partition (i+j) / A.partition (i+j+1)) *
    (A.state (i+1) x / A.state i x),
    continuous_const.mul ((A.state (i+1)).continuous.div (A.state i).continuous
      fun x => (A.state_pos i x).ne')⟩

theorem gain_apply (i j : ℕ) (x : X) :
    A.gain i j x = (A.partition (i+j) / A.partition (i+j+1)) *
      (A.state (i+1) x / A.state i x) := rfl

theorem gain_pos (i j : ℕ) (x : X) : 0 < A.gain i j x :=
  mul_pos (div_pos (A.partition_pos _) (A.partition_pos _))
    (div_pos (A.state_pos _ _) (A.state_pos _ _))

theorem mean_scale (i j : ℕ) (F : C(X,ℝ)) :
    A.mean i j (A.gain i j * F) = A.mean (i+1) j F := by
  rw [mean,mean,← integral_div,← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  rw [ContinuousMap.mul_apply,gain_apply,show i+1+j=i+j+1 by omega]
  have hi := A.state_pos i x
  have hp := A.partition_pos (i+j)
  have hq := A.partition_pos (i+j+1)
  field_simp

theorem mean_one (i j : ℕ) : A.mean i j 1 = 1 := by
  simp only [mean,ContinuousMap.one_apply,one_mul]
  change A.pairing (A.state i) (A.state j) / _ = _
  rw [state_pairing,div_self (A.partition_pos _).ne']

theorem mean_gain (i j : ℕ) : A.mean i j (A.gain i j) = 1 := by
  simpa only [mul_one,mean_one] using A.mean_scale i j 1

theorem integral_gain (i j : ℕ) :
    (∫ z, A.gain i (j+1) z.1 ∂(A.edge i j).toMeasure) = 1 := by
  rw [edge_first,mean_gain]

theorem extend_left (i j : ℕ) (F : X × X → ℝ) :
    (∫ z, F z * A.gain i (j+1) z.1 ∂(A.edge i j).toMeasure) =
      ∫ z, F z ∂(A.edge (i+1) j).toMeasure := by
  rw [integral_edge,integral_edge,← integral_div,← integral_div]
  apply integral_congr_ae
  filter_upwards with z
  simp only [gain_apply,density_apply,show i+(j+1)=i+1+j by omega,
    show i+1+1+j=i+1+j+1 by omega]
  have hi := A.state_pos i z.1
  have hp := A.partition_pos (i+1+j)
  have hq := A.partition_pos (i+1+j+1)
  field_simp

theorem extend_right (i j : ℕ) (F : X × X → ℝ) :
    (∫ z, F z * A.gain j (i+1) z.2 ∂(A.edge i j).toMeasure) =
      ∫ z, F z ∂(A.edge i (j+1)).toMeasure := by
  rw [integral_edge,integral_edge,← integral_div,← integral_div]
  apply integral_congr_ae
  filter_upwards with z
  simp only [gain_apply,density_apply,show j+(i+1)=i+1+j by omega,
    show i+1+(j+1)=i+1+j+1 by omega]
  have hj := A.state_pos j z.2
  have hp := A.partition_pos (i+1+j)
  have hq := A.partition_pos (i+1+j+1)
  field_simp

theorem gain_step (i j : ℕ) (G : C(X,ℝ)) :
    (∫ z, A.gain i (j+1) z.1 * G z.2 ∂(A.edge i j).toMeasure) =
      ∫ z, A.gain (i+1) j z.2 * G z.2 ∂(A.edge i j).toMeasure := by
  have he := A.edge_second i j (A.gain (i+1) j * G)
  rw [mean_scale] at he
  simp only [ContinuousMap.mul_apply] at he
  rw [he]
  simp_rw [mul_comm (A.gain i (j+1) _)]
  rw [extend_left,edge_second]

def score (i j : ℕ) : C(X,ℝ) :=
  ⟨fun x => A.gain i j x * Real.log (A.gain i j x),
    (A.gain i j).continuous.mul ((A.gain i j).continuous.log
      fun x => (A.gain_pos i j x).ne')⟩

def cost (i j : ℕ) : ℝ := A.mean i j (A.score i j)

theorem cost_first (i j : ℕ) :
    (∫ z, A.gain i (j+1) z.1 * Real.log (A.gain i (j+1) z.1) ∂(A.edge i j).toMeasure) =
      A.cost i (j+1) := A.edge_first i j (A.score i (j+1))

theorem cost_second (i j : ℕ) :
    (∫ z, A.gain (i+1) j z.2 * Real.log (A.gain (i+1) j z.2) ∂(A.edge i j).toMeasure) =
      A.cost (i+1) j := A.edge_second i j (A.score (i+1) j)

def loss (i j : ℕ) : ℝ := A.cost i (j+1) - A.cost (i+1) j

end Transfer

end QFTModel.ONModel3D.StatisticalMechanics.Prism
end
