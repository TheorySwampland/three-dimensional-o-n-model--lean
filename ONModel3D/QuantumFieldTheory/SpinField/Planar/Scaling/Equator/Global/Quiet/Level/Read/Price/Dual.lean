module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Price.Inward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Dual.Countable
import UniqueCFT.Conformal.Modular.Tomita
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Tactic.Linarith

/-! Disk duality follows from reflection after removing one
circular seam through the centre. For the inward approximations
one only needs duality at arbitrarily small distances. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Price

open Filter Metric Set Strong Cut
open Loop.Time
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {τ : ℕ → ℝ} {V : Filter Light.Index}
    {N : Set ℂ} {c : ℂ} {d δ : ℝ}

local notation "M" => planeNet G.net

private theorem outside (hd : 0 < d) :
    Corner.circle c d '' (ball c d \ sphere (c+1) 1) ⊆ outer c d := by
  rintro _ ⟨z,hz,rfl⟩
  have h : z ≠ c := fun e => hz.2 (by simp [e])
  have hu := dist_pos.mpr h
  have hl := mem_ball.mp hz.1
  rw [outer,mem_compl_iff,mem_closedBall,not_le,Corner.circle,dist_eq_norm,
    add_sub_cancel_left,norm_smul,Corner.flip_norm,Real.norm_of_nonneg (sq_nonneg _),
    ← dist_eq_norm,← div_eq_mul_inv,lt_div_iff₀ hu,sq]
  exact mul_lt_mul_of_pos_left hl hd

theorem disk (m : Seamless M) (h : Corner.Circles G) (c : ℂ) (hd : 0 < d) :
    (M (ball c d)).commutant = M (outer c d) := by
  refine le_antisymm ?_ (m.planar.locality (disjoint_compl_left.mono_right ball_subset_closedBall))
  obtain ⟨k,hk⟩ := h c d hd
  have h₁ : (mirror k).image (M (ball c d)) = (M (ball c d)).commutant :=
    conjugation_image k.1 k.2
  have h₂ : c ∉ ball c d \ sphere (c+1) 1 :=
    fun hc => hc.2 (by simp)
  have h₃ := congrArg (mirror k).image
    ((Refined.Cell.circle m (c+1) one_pos).remove (A := ball c d) isOpen_ball isBounded_ball)
  rw [← h₁,h₃,hk _ (isOpen_ball.sdiff isClosed_sphere) h₂]
  exact m.planar.isotone (outside hd)

theorem dual_disk (m : Seamless M) (h : Corner.Circles G) (c : ℂ) (hd : 0 < d) :
    DualAt M (ball c d) := by
  rw [DualAt,closure_ball _ hd.ne']
  change (M (outer c d)).commutant = _
  rw [← disk m h c hd,VonNeumannAlgebra.commutant_commutant]

theorem dual_empty (m : Seamless M)
    (h : ∀ Y ∈ (M univ).commutant, ∃ a : ℂ, Y = a • (1 : H →L[ℂ] H)) :
    DualAt M ∅ := by
  rw [DualAt,closure_empty,compl_empty]
  refine le_antisymm ?_ (m.planar.locality disjoint_bot_left)
  intro Y hY
  obtain ⟨a,rfl⟩ := h Y hY
  exact (M ∅).toStarSubalgebra.smul_mem (one_mem _) a

theorem bed_dual [TopologicalSpace.SeparableSpace H] (q : Lower.Source G τ V)
    (h : DualAt M ∅) (ho : IsOpen N) (c : ℂ) (d : ℝ) (hδ : 0 < δ) :
    ∃ u ∈ Ioo 0 δ, DualAt M (bed N c d u) := by
  let D (r : ℝ) := bed N c d (-r)
  let I := {r : ℝ | r < 0 ∧ (D r).Nonempty}
  have he := Refined.Dual.countable_exception q (I := I) (D := D)
    (fun r hr => isBounded_ball.subset ((bed_subset ho (neg_nonneg.mpr hr.1.le)).trans
      inter_subset_right)) (fun r _ => bed_open N c d (-r)) (fun _ hr => hr.2) (by
      intro r _ t _ hrt z hz
      have hi : closure (D r) ⊆ {x | -r ≤ depth N c d x} :=
        closure_minimal (fun _ h => (show -r < _ from h).le)
          (isClosed_le continuous_const (continuous_depth N c d))
      exact lt_of_lt_of_le (neg_lt_neg hrt) (hi hz))
  obtain ⟨r,hr,hl,hu⟩ := (he.dense_compl ℝ).exists_between (neg_neg_of_pos hδ)
  refine ⟨-r,⟨neg_pos.mpr hu,by linarith only [hl]⟩,?_⟩
  change DualAt M (D r)
  rcases (D r).eq_empty_or_nonempty with hd|hd
  · rwa [hd]
  exact by_contra fun hn => hr ⟨⟨hu,hd⟩,hn⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Price
