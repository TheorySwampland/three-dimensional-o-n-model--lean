module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Limit.Pointwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A limit unitary exists if the conjugations and their inverses stabilize on a cyclic algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost

open Set Real Metric
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (plane shadow develop above below)

variable {a c h r u t s w : ℝ} {x y z : ℂ}

open Loop.Time hiding plane
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion (Ground)
open Corner.Thin (Advance)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {X : H} {V U : Motion H} {A B : Set ℂ}
    {τ : ℕ → ℝ} {ℱ : Filter Light.Index}

local notation "𝓜" => planeNet G.net

open Filter
open scoped Topology

namespace Limit

variable {W Z : ℕ → Motion H} {M N : VonNeumannAlgebra H}


def Settles (W : ℕ → Motion H) (X : H) : Prop :=
  ∃ M : VonNeumannAlgebra H, Cyclic M X ∧
    ∀ A ∈ M, ∃ B : H →L[ℂ] H, ∀ᶠ n in atTop, (W n).conjStarAlgEquiv A = B

theorem Settles.cauchy (p : Settles W X)
    (h : Tendsto (fun n => W n X) atTop (𝓝 X)) (x : H) : CauchySeq (fun n => W n x) := by
  obtain ⟨M,hm,hs⟩ := p
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  obtain ⟨_,⟨A,rfl⟩,hA⟩ := Metric.mem_closure_iff.mp (hm x) (ε/3) (by positivity)
  change dist x (A.val X) < ε/3 at hA
  obtain ⟨B,hB⟩ := hs A.val A.property
  have ht : Tendsto (fun n => W n (A.val X)) atTop (𝓝 (B X)) := by
    refine ((B.continuous.tendsto _).comp h).congr' ?_
    filter_upwards [hB] with n hn
    change B (W n X) = _
    rw [← hn]
    change W n (A.val ((W n).symm (W n X))) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq (ε/3) (by positivity)
  refine ⟨N,fun n hn m hm => ?_⟩
  have hd := dist_triangle (W n x) (W n (A.val X)) (W m x)
  have he := dist_triangle (W n (A.val X)) (W m (A.val X)) (W m x)
  rw [(W n).isometry.dist_eq] at hd
  rw [(W m).isometry.dist_eq,dist_comm (A.val X) x] at he
  linarith only [hd,he,hA,hN n hn m hm]

omit [CompleteSpace H] in
private theorem continuous_limit {f : H → H} (p : ∀ x, Tendsto (fun n => W n x) atTop (𝓝 (f x)))
    {g : ℕ → H} {x : H} (h : Tendsto g atTop (𝓝 x)) :
    Tendsto (fun n => W n (g n)) atTop (𝓝 (f x)) := by
  have he := (tendsto_iff_dist_tendsto_zero.mp h).add
    (tendsto_iff_dist_tendsto_zero.mp (p x))
  rw [zero_add] at he
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) he
  have hd := dist_triangle (W n (g n)) (W n x) (f x)
  rw [(W n).isometry.dist_eq] at hd
  exact hd

theorem exists_motion (p : Settles W X) (q : Settles (fun n => (W n)⁻¹) X)
    (h : Tendsto (fun n => W n X) atTop (𝓝 X)) :
    ∃ U : Motion H, Pointwise W U ∧ U X = X := by
  have h' : Tendsto (fun n => (W n)⁻¹ X) atTop (𝓝 X) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine (tendsto_iff_dist_tendsto_zero.mp h).congr fun n => ?_
    change _ = dist ((W n).symm X) X
    conv_rhs => rw [← (W n).isometry.dist_eq,LinearIsometryEquiv.apply_symm_apply]
    exact dist_comm _ _
  choose f hf using fun x => cauchySeq_tendsto_of_complete (p.cauchy h x)
  choose g hg using fun x => cauchySeq_tendsto_of_complete (q.cauchy h' x)
  let U : Motion H := {
    toFun := f
    invFun := g
    map_add' := fun x y => tendsto_nhds_unique (hf _) (((hf x).add (hf y)).congr fun n =>
      (map_add (W n) x y).symm)
    map_smul' := fun c x => tendsto_nhds_unique (hf _) (((hf x).const_smul c).congr fun n =>
      (map_smul (W n) c x).symm)
    left_inv := fun x => tendsto_nhds_unique (continuous_limit hg (hf x))
      (tendsto_const_nhds.congr fun n => ((W n).symm_apply_apply x).symm)
    right_inv := fun x => tendsto_nhds_unique (continuous_limit hf (hg x))
      (tendsto_const_nhds.congr fun n => ((W n).apply_symm_apply x).symm)
    norm_map' := fun x => tendsto_nhds_unique (hf x).norm
      (tendsto_const_nhds.congr fun n => ((W n).norm_map x).symm) }
  exact ⟨U,hf,tendsto_nhds_unique (hf X) h⟩

end Limit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost
end
