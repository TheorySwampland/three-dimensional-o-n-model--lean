module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Grid
import Mathlib.Analysis.Normed.Module.FiniteDimension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Pair.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Sign


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Kernel

open Critical MeasureTheory Filter
open NonGaussian (betaChi)
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry (radius_smul continuous_radius)
open Equator.Rigid (Measured)
open Equator.Law (dimension)
open scoped Topology

/-- In physical units the insertion sites range over one compact
set disjoint from all coincidence planes. -/
def region (m : ℕ) (δ L : ℝ) : Set (Config 2 m) :=
  {z | (∀ r, radius (z r) ≤ L) ∧ ∀ k l, k ≠ l → δ ≤ radius (z k-z l)}

variable {δ L : ℝ} {m : ℕ} {x : Config 2 m} {s : Spacing}

theorem injective (hδ : 0 < δ) (hx : x ∈ region m δ L) :
    Function.Injective x := by
  intro a b he
  by_contra hn
  have hh := (hx.2 a b hn)
  rw [he,sub_self] at hh
  exact hδ.not_ge (by simpa [radius] using hh)

theorem compact (δ : ℝ) (hL : 0 < L) (m : ℕ) :
    IsCompact (region m δ L) := by
  have hx (i : Fin m) : Continuous (fun x : Config 2 m => radius (x i)) :=
    continuous_radius.comp (continuous_apply i)
  have hd (i j : Fin m) : Continuous (fun x : Config 2 m => radius (x i - x j)) :=
    continuous_radius.comp ((continuous_apply i).sub (continuous_apply j))
  have hc : IsClosed (region m δ L) := by
    simp only [region,Set.ofPred_and,Set.ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_le (hx i) continuous_const).inter
      (isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_iInter fun _ => isClosed_le continuous_const (hd i j))
  refine (isCompact_closedBall (0 : Config 2 m) L).of_isClosed_subset hc ?_
  intro x h
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg hL.le).mpr fun i => (Collision.norm_le_radius _).trans (h.1 i)

def normalize (s : Spacing) (x : Config 2 m) : Config 2 m := s.val⁻¹ • x

theorem mem (s : Spacing)
    (hb : ∀ r, radius (x r) ≤ L * s.val)
    (hd : ∀ k l, k ≠ l → δ * s.val ≤ radius (x k-x l)) :
    normalize s x ∈ region m δ L := by
  constructor
  · intro r
    rw [normalize, Pi.smul_apply,radius_smul (inv_pos.mpr s.property).le]
    exact (inv_mul_le_iff₀ s.property).mpr ((hb r).trans_eq (mul_comm ..))
  intro i j hij
  rw [normalize,Pi.smul_apply,Pi.smul_apply,← smul_sub,radius_smul (inv_pos.mpr s.property).le]
  exact (le_inv_mul_iff₀ s.property).mpr ((mul_comm ..).le.trans (hd i j hij))

/-- The bound is uniform in the scale. The tail on the chosen mesh
can be taken after fixing that scale. -/
theorem uniform {A : Type*} {d : ℕ → ℕ → A → Config 2 m} {g : ℕ → ℕ → A → ℝ}
    {F : Config 2 m → ℝ} {U : Set ℝ} (hL : 0 < L) (ho : IsOpen U)
    (hf : ∀ x ∈ region m δ L, F x ∈ U)
    (ht : ∀ j, ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
      ∀ a : ℕ → A, ∀ x ∈ region m δ L, Tendsto (fun i => d j (k i) (a i)) atTop (𝓝 x) →
      Tendsto (fun i => g j (k i) (a i)) atTop (𝓝 (F x))) :
    ∀ j, ∀ᶠ i in atTop, ∀ a : A, d j i a ∈ region m δ L → g j i a ∈ U := by
  intro j
  by_contra hn
  obtain ⟨v,hv,hb⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
  push Not at hb
  choose a ha hz using hb
  obtain ⟨x,hx,k,hk,hl⟩ := (compact δ hL m).tendsto_subseq ha
  have ht' := ht j (v ∘ k) (hv.comp hk.tendsto_atTop) (a ∘ k) x hx hl
  obtain ⟨i,hi⟩ := (ht'.eventually (ho.eventually_mem (hf x hx))).exists
  exact hz (k i) hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Kernel
end
