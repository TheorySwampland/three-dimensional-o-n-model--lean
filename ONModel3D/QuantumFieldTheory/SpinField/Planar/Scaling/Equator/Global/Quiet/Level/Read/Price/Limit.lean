module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Price.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Slit.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Opening.Inward
import Mathlib.Tactic.Positivity

/-! Pass from dual approximations to the original condition.
For a fixed finite test the upper partner converges by inner
approximation. On the lower partner monotonicity suffices. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Price

open Filter Metric Set Strong Cut Mix
open Loop.Time
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.Isolated (planeNet_openLimit)
open UniqueCFT.Modular.Inclusion (Ground)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {τ : ℕ → ℝ} {V : Filter Light.Index}
    {F Q : VonNeumannAlgebra H} {D : ℝ → VonNeumannAlgebra H}
    {N A B : Set ℂ} {c : ℂ} {b d C s : ℝ} {k : ℕ}

theorem limit (x : H) (hf : Factor F)
    (hm : Antitone D) (ha : Apart F (join (D 0) Q))
    (hs : ∃ σ : ℕ → ℝ, (∀ n, 0 < σ n) ∧
      Inner (direction x) (fun n => join (D (σ n)) Q) (join (D 0) Q))
    (h : ∀ δ : ℝ, 0 < δ → ∃ u ∈ Ioo 0 δ, s^6*gain F (D u) (join (D u) Q) x ≤ C) :
    s^6*gain F (D 0) (join (D 0) Q) x ≤ C := by
  by_cases hx : x = 0
  · obtain ⟨_,_,hh⟩ := h 1 one_pos
    rw [hx,gain_zero] at hh ⊢
    exact hh
  obtain ⟨σ,hσ,hi⟩ := hs
  have hn := norm_direction hx
  have ht := (((hi.mutual_tendsto hn hf ha).const_mul (‖x‖^2)).sub_const
    (Mix.value F (D 0) x)).const_mul (s^6)
  refine le_of_tendsto ht (.of_forall ?_)
  intro n
  obtain ⟨u,hu,he⟩ := h (σ n) (hσ n)
  have h₁ := hm hu.1.le
  have h₂ := hm hu.2.le
  refine le_trans ?_ he
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ s^6)
  refine sub_le_sub ?_ ?_
  · exact mul_le_mul_of_nonneg_left (hf.mutual_mono hn (join_mono h₂ le_rfl)
      (ha.mono le_rfl (join_mono h₁ le_rfl))) (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left (hf.mutual_mono hn h₁ (ha.mono le_rfl (le_join_left _ _)))
    (sq_nonneg _)

local notation "M" => planeNet G.net

private theorem pass [TopologicalSpace.SeparableSpace H] (q : Lower.Source G τ V)
    (h₀ : DualAt M ∅) (ho : IsOpen N) (hf : Factor F) (x : H)
    (hi : Apart F (M (pool N c d 0))) {δ : ℝ} (hδ : 0 < δ)
    (hp : ∀ u ∈ Ioc 0 δ, DualAt M (bed N c d u) →
      s^6 * gain F (M (bed N c d u)) (M (pool N c d u)) x ≤ C) :
    s^6 * gain F (M (bed N c d 0)) (M (pool N c d 0)) x ≤ C := by
  have m : Seamless M := ⟨q.planar,q.circles⟩
  have he : IsOpen (outer c d) := isClosed_closedBall.isOpen_compl
  have hm : Antitone (fun u => M (bed N c d u)) :=
    fun _ _ huv => q.planar.isotone (fun _ hx => lt_of_le_of_lt huv hx)
  have hu (u : ℝ) : M (pool N c d u) = join (M (bed N c d u)) (M (outer c d)) :=
    Opening.union_net m (bed_open N c d u) he
  rw [hu 0] at hi ⊢
  refine limit (D := fun u => M (bed N c d u)) (Q := M (outer c d)) (s := s)
    x hf hm hi (Opening.inset_inner m (continuous_depth N c d) he (direction x)) ?_
  intro r hr
  obtain ⟨u,hu',hd⟩ := bed_dual q h₀ ho c d (lt_min hr hδ)
  obtain ⟨hr',hδ'⟩ := lt_min_iff.mp hu'.2
  have hh := hp u ⟨hu'.1,hδ'.le⟩ hd
  rw [hu u] at hh
  exact ⟨u,⟨hu'.1,hr'⟩,hh⟩

theorem slit [TopologicalSpace.SeparableSpace H] (q : Lower.Source G τ V)
    (hc : Corner.Circles G) (h₀ : DualAt M ∅) (hC : 1 ≤ C) (h : Inward G k b C)
    (g : Cut.Chart N c d b k) (hA : IsOpen A) (ha : A ⊆ closedBall c (d/4))
    (he : Disjoint N A) (hB : IsOpen B) (hb : ball c (2*d) ⊆ B) (hD : DualAt M B) :
    SlitBound (M B) G.vacuum (M (N ∩ ball c d))
      (join (M (N ∩ ball c d)) (M (ball c d)).commutant) (M A) C := by
  have m : Seamless M := ⟨q.planar,q.circles⟩
  have ho : IsOpen (outer c d) := isClosed_closedBall.isOpen_compl
  have hu : M (pool N c d 0) = join (M (bed N c d 0)) (M (outer c d)) :=
    Opening.union_net m (bed_open N c d 0) ho
  have hi : Apart (M A) (M (pool N c d 0)) := q.planar.locality (g.separate le_rfl ha he)
  rw [disk m hc c g.size,← bed_zero g.opened c d,← hu]
  refine ⟨hC,Opening.open_matrix q.planar (planeNet_openLimit G.net) (bed_open N c d 0),
    Opening.open_matrix q.planar (planeNet_openLimit G.net) (pool_open N c d 0),
    q.planar.isotone (show bed N c d 0 ⊆ pool N c d 0 from subset_union_left),hi.symm,?_⟩
  intro Y hy s hs hY F hf hF
  obtain ⟨δ,hδ,hh⟩ := h g hA ha he hB hb hD s hs
  exact pass q h₀ g.opened hf (Y G.vacuum) (hi.mono hF le_rfl) hδ
    fun u hu hd => hh u hu hd Y hy hY F hf hF

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Price
