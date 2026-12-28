module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Assembly.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Assembly.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Coarse.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Pair

/-! A reciprocal physical mesh can be chosen independently of the
underlying lattice subsequence. Its smallest enclosing dyadic scale
still tends to zero at the logarithmic cutoff from the lattice Ward law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net

open Critical NonGaussian QFTInfra.Foundation MeasureTheory Filter
open Critical.Interaction hiding radius
open scoped Topology RealInnerProductSpace

namespace Passage

open Scaling Fixed Fixed.Construction Fixed.Construction.Mesh
open QFTInfra.WightmanAxiom (JointDistribution)
open OrderedPhase.Wick (abs_integral_mul_le_sqrt)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → shiftSpin
open Response (mesh velocity)
open Response.Cell (product)
open Response.Smoothing (pair_zero pair_continuous read read_moment read_continuous)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {N : MomentFamily 2}
    {J : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ c : ℝ} {m : ℕ → ℕ}
    {W : Grid.Window} {H : Grid.Marks} {k : ℕ} {hk : 1 ≤ (k:ℝ)}
    {B C M A : ℝ} {X Y : Observable} {u : Response.Test}

open Law.Limit (discrete ordinary spacing reciprocal Pairing)
open Law.Sensor (table intensity measurement)
open Response.Root (entry weights)
variable {ℓ : ℝ} {a b : Spacing} {v : Site}

def steps (t : ℝ) : ℕ := ⌊t⁻¹⌋₊ + 1

theorem steps_pos (t : ℝ) : 0 < steps t := Nat.succ_pos _

def pitch (t : ℝ) : Spacing := Law.Limit.reciprocal (steps t) (steps_pos t)

theorem pitch_le (t : ℝ) : (pitch t).val ≤ 1 := by
  have hs : (1:ℝ) ≤ steps t := by exact_mod_cast steps_pos t
  exact inv_le_one_of_one_le₀ hs

theorem pitch_tendsto :
    Tendsto (fun t => (pitch t).val) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  have hs : Tendsto steps (𝓝[>] (0:ℝ)) atTop :=
    tendsto_atTop_mono (fun t => Nat.le_succ _) (tendsto_nat_floor_atTop.comp
      tendsto_inv_nhdsGT_zero)
  exact tendsto_nhdsWithin_iff.mpr
    ⟨(tendsto_natCast_atTop_atTop.comp hs).inv_tendsto_atTop,
      Eventually.of_forall fun t => (pitch t).property⟩

def cutoff (A t : ℝ) := depth A (pitch t).val

theorem cutoff_one (hA : 0 ≤ A) (t : ℝ) : 1 ≤ cutoff A t :=
  depth_one hA (pitch t).property (pitch_le t)

def level (hA : 0 ≤ A) (t : ℝ) : ℕ :=
  Classical.choose (exists_nat_pow_near (cutoff_one hA t) one_lt_two)

theorem level_bounds (hA : 0 ≤ A) (t : ℝ) :
    2 ^ level hA t ≤ cutoff A t ∧ cutoff A t ≤ 2 ^ (level hA t + 1) := by
  have h := Classical.choose_spec (exists_nat_pow_near (cutoff_one hA t) one_lt_two)
  exact ⟨h.1,h.2.le⟩

theorem pitch_small (hA : 0 ≤ A) :
    Tendsto (fun t => (pitch t).val * 2 ^ level hA t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hv := (Response.Coarse.width_tends A).comp pitch_tendsto
  refine squeeze_zero (fun t => mul_nonneg (pitch t).property.le
    (pow_nonneg zero_le_two _)) ?_ hv
  exact fun t => mul_le_mul_of_nonneg_left (level_bounds hA t).1 (pitch t).property.le

def program (hA : 0 ≤ A) (u : Response.Test) : Schedule where
  region := tsupport (field u)
  left := tsupport ⇑u.left
  right := tsupport ⇑u.right
  compact := (strain_isWindow (Response.velocity_compact u.compact_stream)).1
  compact_left := u.compact_left
  compact_right := u.compact_right
  apart_left := Set.disjoint_left.mpr fun x hx hy => Response.strain_off (u.inner x hy) hx
  apart_right := Set.disjoint_left.mpr fun x hx hy =>
    Response.strain_off (a := 0) (u.outer x hy) hx
  apart := u.apart
  a := pitch
  depth := level hA
  f := fun _ => u.left
  g := fun _ => u.right
  small := pitch_small hA
  windows := ⟨max (∫ y, |u.left y|) (∫ y, |u.right y|),
    Eventually.of_forall fun _ =>
      ⟨Set.Subset.rfl,Set.Subset.rfl,le_max_left _ _,le_max_right _ _⟩⟩

theorem program_end (hA : 0 ≤ A) (u : Response.Test) :
    (program hA u).EndScale (cutoff A) :=
  Eventually.of_forall (level_bounds hA)

end Passage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net
end
