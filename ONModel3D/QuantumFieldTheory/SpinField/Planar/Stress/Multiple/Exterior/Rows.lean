module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Exterior.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Split.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Difference

/-!
# A common exterior estimate for every slot

Compactness fixes one chart size. The remaining estimate depends on
the number and polarizations of the insertions but is independent of
the configuration and of ratios of spectator widths.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Exterior

open Filter Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Insertion.Radial Fixed.Construction
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a r : ℝ}
    {ι X E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ι → ℝ} {C : ℝ} {d : ℕ} {F : (ι → ℝ) → X → E}

open Stress.Geometry Insertion Insertion.Radial

open Fixed.Shell.Visitor (labels)
open Difference (MagneticSpace)

variable {B δ t : ℝ} {k m n : ℕ} {o : Point 2} {x : Config 2 k}
    {y : Config 2 m} {D : Tensor} {w : Fin k → ℝ} {f : ℝ → ℝ}

open Difference (Rows width)
open Expansion.Compact (packed)

theorem width_inv (a : ℝ) (N d : ℕ) :
    (width a N)⁻¹ ^ d = (a⁻¹)^d * (2:ℝ)^(N*d) := by
  rw [width,inv_div,div_eq_mul_inv,mul_pow,pow_mul,mul_comm]

theorem rows (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (B : ℝ) (A : Fin k → Tensor) (l : Fin m → Fin 2)
    {L : Set (Config 2 (k+m))} (hL : IsCompact L) (hd : ∀ v ∈ L, Function.Injective v) :
    ∃ a C, Rows (fun w (v : L) => packed K Δ B A w l v.val) K Δ a
      (fun _ => 3) C (7*k+2*m) := by
  obtain ⟨a,ha,hu,hsp⟩ := compact_spaced hL hd
  let q := (4*a)⁻¹
  let d := 7*k + 2*m
  have hq : 0 < q := by unfold q; positivity
  choose C hC hslot using slot hν hS h ha hu B A m
  let u (i : Fin k) := Expansion.probe (magneticExtension K) Δ B (A i) [] q
  let expense (i : Fin k) := C i * (a⁻¹)^d * ‖u i (2*a)‖
  have hc (i) : 0 ≤ expense i :=
    mul_nonneg (mul_nonneg (hC i) (by positivity)) (norm_nonneg _)
  refine ⟨a,∑ i, expense i,ha,Finset.sum_nonneg (fun i _ => hc i),fun _ => by norm_num,?_⟩
  intro i w N hw v
  have hs := (hsp v.val v.property).data ha
  have hs' := hs.shrink (Difference.width_pos ha N)
    (by simpa using Difference.width_le ha.le (Nat.zero_le N))
  obtain ⟨T,hT,he⟩ := hslot i hs' hw l
  have hp := Expansion.probe_nil_propagates hν hS h B (A i) hq
    (by positivity : 0 < 2*a) (scale_small ha le_rfl)
  refine ⟨u i,T,hp,?_,he⟩
  refine (mul_le_mul_of_nonneg_right hT (norm_nonneg _)).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ => hc j) (Finset.mem_univ i)) (by positivity)))
  rw [width_inv]
  exact le_of_eq (by unfold expense d; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Exterior
end
