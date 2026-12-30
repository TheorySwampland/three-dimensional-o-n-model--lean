module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Defect.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Partition.Seam
import Mathlib.Tactic.Linarith

/-! A regional form of the four-term estimate. The reference base
and the largest region may be enlarged to make room for the removable
interface. The error still uses the original lower base. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Defect

open Filter MeasureTheory Set
open Level.Relative
open Corner.Mix
open Corner.Linear (BinaryMix split_small)
open Read.Mix (direction norm_direction direction_unit direction_smul direction_tendsto expect_smul)
open Corner.Linear (cost FiniteAt Supported Recovers relative_spectral direction_read recovers)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Kosaki (integrand)
open scoped Topology InnerProductSpace ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N A B F P Q Z : VonNeumannAlgebra H} {x y z u v Ω : H} {p q s t C D ε b : ℝ}
    {Y V : H →L[ℂ] H}

open Thin (Changes window_join)
open Corner.Partition (ChangesPair partition_changes)
open Loop.Time
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)

variable {O : Set ℂ} {G : Ground H} {V₀ : Filter Light.Index} {τ : ℕ → ℝ}

/-- An allowance on all subregions of a common open window. -/
structure Small (O : Set ℂ) (k : Set ℂ → ℝ) (ε : ℝ) : Prop where
  mono : ∀ {A B}, A ⊆ B → B ⊆ O → k A ≤ k B
  nonneg : ∀ {A}, A ⊆ O → 0 ≤ k A
  bound : ∀ {A}, A ⊆ O → k A ≤ ε

/-- A common charge tolerance works for every pair of geometric changes
and every positive thickness. -/
def Regional (N : Set ℂ → VonNeumannAlgebra H) (O : Set ℂ) (x Ω : H) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, 0 < b ∧ ∃ k, Small O k ε ∧
    ∀ {D I J E F G A B : Set ℂ}, ChangesPair D I J E F G A → F ⊆ B → G ⊆ B → A ⊆ B → B ⊆ O →
      ∀ t : ℝ, 0 < t →
      (∀ P Q Z, Changes D I J P Q Z →
        chargeAt Ω (N P) (N Q) (N Z) ≤ ENNReal.ofReal (b*t)) →
        reading (N F) x Ω + reading (N G) x Ω ≤
          reading (N B) x Ω + reading (N A) x Ω + ε*t + (k B - k E)

theorem regional (q : Lower.Source G τ V₀) (ho : IsOpen O) (hb : Bornology.IsBounded O)
    (h : Corner.Approx.Ready (planeNet G.net O) x G.vacuum) :
    Regional (planeNet G.net) O x G.vacuum := by
  let N := planeNet G.net
  have hn : Monotone N := q.planar.isotone
  intro ε hε
  obtain ⟨b,hb',k,hk,he⟩ := estimate h (q.planar.matrix _ ho hb) q.unit hε
  refine ⟨b,hb',fun A => k (N A),⟨fun h₁ h₂ => hk.mono _ _ (hn h₁) (hn h₂),
    fun h₁ => hk.nonneg _ (hn h₁),fun h₁ => (hk.mono _ _ (hn h₁) le_rfl).trans hk.bound⟩,?_⟩
  intro D I J E F G' A B u hF hG hA hB t ht hv
  obtain ⟨P,Q,Z,d,he₁,hp,hf,hq,hz,hg⟩ := partition_changes q u
  have hs := hq.trans (union_subset hF hA)
  have ht' := hz.trans hG
  have hQ : Q ⊆ O := hs.trans hB
  have hP : P ⊆ O := d.mono.trans hQ
  have hZ : Z ⊆ O := ht'.trans hB
  have hJ : join (N Q) (N Z) ≤ N B := join_le.mpr ⟨hn hs,hn ht'⟩
  have h₀ := hn hB
  have htest : Test (N O) (N P) (N Q) (N Z) := by
    refine ⟨hJ.trans h₀,hn d.mono,q.planar.locality d.apart,
      q.planar.matrix _ d.first (hb.subset hP),q.planar.matrix _ d.second (hb.subset hQ),
      q.planar.matrix _ d.test (hb.subset hZ),?_,?_⟩
    · unfold N
      rw [← window_join q d.first d.test]
      exact q.planar.matrix _ (d.first.union d.test) (hb.subset (union_subset hP hZ))
    · unfold N
      rw [← window_join q d.second d.test]
      exact q.planar.matrix _ (d.second.union d.test) (hb.subset (union_subset hQ hZ))
  have h₁ := he htest t ht (hv _ _ _ d)
  have hx := h.1
  have h₂ := reading_mono (hx.mono q.unit (hn hQ)) q.unit (hn hf)
  have h₃ := reading_mono (hx.mono q.unit ((join_mono (hn d.mono) le_rfl).trans htest.outer))
    q.unit hg
  have h₄ := reading_mono (hx.mono q.unit h₀) q.unit hJ
  have h₅ := reading_mono (hx.mono q.unit (hn (hA.trans hB))) q.unit (hn hp)
  have h₆ := hk.mono _ _ hJ h₀
  have h₇ := hk.mono _ _ (hn he₁) (hn hP)
  change reading (N F) x _ + reading (N G') x _ ≤
    reading (N B) x _ + reading (N A) x _ + _ + (k (N B) - k (N E))
  unfold N at *
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Defect
