module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror.Displace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume.Nested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume.Center
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Transfer.Extent

/-! The scalar bounds for a change of net, separated into a gain for odd
readings, the return from parallel mirrors to a closed wall, and the
prediction of the undisplaced sum on the first wall. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root
open Contact (innerRadius)
open Shell (mirror)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

/-- Return from one family of parallel mirrors to the closed wall, on
every row and at radii in a small part of its correlation length. -/
def Mirror.WallTransfer : Prop :=
  ∀ p : ℝ, 0 ≤ p → ∃ (R : ℕ) (θ C : ℝ), 0 < θ ∧ 0 < C ∧
    ∀ (b : Length.Band) (r L : ℕ) (X : Ω → ℝ) (A : ℝ), 1 ≤ r → R ≤ r → 2*r ≤ L →
      (L:ℝ) * m b ≤ θ → Continuous X → DependsOn X (box r : Set Site) → 0 ≤ A →
      (∀ h : ℕ, 2*r ≤ h → h ≤ L → (h:ℝ)^p * mirror (XY.freeState b) X h ≤ A) →
      (L:ℝ)^p * Volume.prediction b X L ≤ C * ((r:ℝ)^p * Volume.prediction b X r + A)

namespace Design

variable (d : Design)

/-- The sum of all updates without displacement, together with the two
changes of cutoff, is small already on the first wall. -/
def Undisplaced (S : LatticeFamily) (K : Set (FieldLaw 2)) (H q γ : ℝ) : Prop :=
  ∀ᶠ j in atTop, ∀ Q ∈ K, ∀ (b : ℕ → Length.Band) (a z : ℕ → Spacing),
    Realization S b a z Q → ∀ᶠ k in atTop, ∀ N : Nets, d.Pair (a k) j N → ∀ c,
      Volume.prediction (b k) (d.correction N (b k) j c +
        total (2*N.reach) (d.increment N (b k) c)) (d.extent (a k) j) ≤
        H * ((span (a k) (j+1))⁻¹ ^ 3 * d.trim (j+1)^q) * fraction j ^ (3+γ)

variable {d} {a : Spacing} {j : ℕ} {N : Nets}

theorem displaced_split (hp : d.Pair a j N) (b : Length.Band) (c : Part) :
    let V := d.increment N b c
    let S := shiftSum (2*N.reach) V - total (2*N.reach) V
    let T := d.correction N b j c + total (2*N.reach) V
    d.raw b a (j+1) c - d.raw b a j c = T + S ∧
      Continuous S ∧ DependsOn S (box (2*(2*N.reach)) : Set Site) ∧
      Continuous T ∧ DependsOn T (box (2*(2*N.reach)) : Set Site) := by
  intro V S T
  have he : d.raw b a (j+1) c - d.raw b a j c = T + S := by
    rw [hp.split b c]
    unfold T S
    abel
  have hV (u) := hp.local_increment b c u
  have hcS : Continuous S := by
    have h₁ : Continuous (shiftSum (2*N.reach) V) := by
      rw [show shiftSum (2*N.reach) V = fun σ => ∑ u ∈ box (2*N.reach),
        V u (QFTInfra.Lattice.MaximalCorrelation.translate u σ) by
          funext σ
          rw [shiftSum,Finset.sum_apply]]
      exact continuous_finsetSum _ fun u _ => (hV u).1.comp
        (continuous_pi fun x => continuous_apply _)
    have h₂ : Continuous (total (2*N.reach) V) := by
      rw [show total (2*N.reach) V = fun σ => ∑ u ∈ box (2*N.reach), V u σ by
        funext σ
        rw [total,Finset.sum_apply]]
      exact continuous_finsetSum _ fun u _ => (hV u).1
    exact h₁.sub h₂
  have hdS : DependsOn S (box (2*(2*N.reach)) : Set Site) := by
    intro σ τ hs
    simp only [S,Pi.sub_apply,shiftSum,total,Finset.sum_apply]
    refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun u hu => (hV u).2.1 fun x hx => ?_)
      (Finset.sum_congr rfl fun u _ => (hV u).2.1 fun x hx => hs x
        (Finset.mem_coe.mpr (Cut.box_subset (by omega) hx)))
    refine hs _ (Finset.mem_coe.mpr ?_)
    have h := Displacement.add_mem (Finset.mem_coe.mp hx) hu
    rw [show 2*N.reach + 2*N.reach = 2*(2*N.reach) by omega,add_comm x u] at h
    exact h
  have h₁ := d.reach_at a (j+1)
  have h₂ := (d.reach_at a j).trans ((adjacent a j).radius_le d.hA (by norm_num : (0:ℝ) ≤ 204))
  have hx := hp.extent_eq
  rw [extent] at hx
  have hr₁ := d.raw_local b a (j+1) c
  have hr₀ := d.raw_local b a j c
  have hT : T = (d.raw b a (j+1) c - d.raw b a j c) - S := by rw [he]; abel
  have hcT : Continuous T := by rw [hT]; exact (hr₁.1.sub hr₀.1).sub hcS
  refine ⟨he,hcS,hdS,hcT,?_⟩
  rw [hT]
  intro σ τ hs
  refine congrArg₂ (· - ·) (congrArg₂ (· - ·) (hr₁.2 fun x hx' => hs x ?_)
    (hr₀.2 fun x hx' => hs x ?_)) (hdS hs)
  · exact Finset.mem_coe.mpr (Cut.box_subset (by omega) (Finset.mem_coe.mp hx'))
  · exact Finset.mem_coe.mpr (Cut.box_subset (by omega) (Finset.mem_coe.mp hx'))

theorem raw_prediction (d : Design) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ (b : Length.Band) (a : Spacing) (j n : ℕ) (c : Part),
      4 ≤ span a j → 4 ≤ span a (j+1) → d.extent a j ≤ n →
      Volume.prediction b (d.raw b a (j+1) c - d.raw b a j c) n ≤
        P * ((span a (j+1))⁻¹ ^ 3 * d.trim (j+1)^24) := by
  let W := Grid.Window.standard d.k d.hk
  let P₀ := |price W d.k 1|
  refine ⟨9*P₀,by positivity,?_⟩
  intro b a j n c h₀ h₁ hn
  have hs := span_pos a (j+1)
  have hs₀ := span_pos a j
  have h₂ := d.reach_at a (j+1)
  have h₃ := (d.reach_at a j).trans ((adjacent a j).radius_le d.hA (by norm_num : (0:ℝ) ≤ 204))
  have he := d.extent_one a j
  rw [extent] at hn he
  have hn₁ : 1 ≤ n := by omega
  have hb₁ := Volume.scalar_lp W b (Grid.heights d.k d.height) d.hk h₁ (d.trim_one (j+1))
    (le_refl 1) (Cut.box_subset (show Grid.Net.reach (span a (j+1)) (d.trim (j+1)) ≤ 4*n by omega)) c
  have hb₀ := Volume.scalar_lp W b (Grid.heights d.k d.height) d.hk h₀ (d.trim_one j)
    (le_refl 1) (Cut.box_subset (show Grid.Net.reach (span a j) (d.trim j) ≤ 4*n by omega)) c
  have hp₁ := (Volume.prediction_le_norm b hn₁ le_rfl (d.raw_local b a (j+1) c).1).trans hb₁
  have hp₀ := (Volume.prediction_le_norm b hn₁ le_rfl (d.raw_local b a j c).1).trans hb₀
  have hl := (adjacent a j).length_right
  rw [length_at,length_at] at hl
  have hi : (span a j)⁻¹ ≤ 2 * (span a (j+1))⁻¹ := by
    rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ hs₀ hs]
    linarith only [hl]
  have htr : d.trim j ≤ d.trim (j+1) := by
    have h := (adjacent a j).depth_le d.hA
    rwa [schedule_at,schedule_at] at h
  have ht₀ := zero_le_one.trans (d.trim_one j)
  let L := (span a (j+1))⁻¹ ^ 3 * d.trim (j+1)^24
  have hu₁ : Volume.prediction b (d.raw b a (j+1) c) n ≤ P₀ * L := by
    refine hp₁.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self _)
      (mul_nonneg (by positivity) (pow_nonneg (ht₀.trans htr) _))
  have hu₀ : Volume.prediction b (d.raw b a j c) n ≤ P₀ * (8*L) := by
    refine hp₀.trans ?_
    rw [mul_assoc]
    refine mul_le_mul (le_abs_self _) ?_ (by positivity) (abs_nonneg _)
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hi 3)
      (pow_le_pow_left₀ ht₀ htr 24) (by positivity) (by positivity)).trans_eq ?_
    unfold L
    ring
  exact (Volume.prediction_sub_le b n (d.raw_local b a (j+1) c).1 (d.raw_local b a j c).1).trans
    ((add_le_add hu₁ hu₀).trans_eq (by unfold L; ring))

end Design
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian
end
