module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Lift

/-! Enlargement of a frame gives one increment on the original side
and one on the other side of the graph. Only a local inclusion in a
slightly wider frame is used on the latter side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Set Loop.Time
open Strong.Opening (dual_test frameCharge separate_frame union_net)
open Refined.Cell (Seam)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {τ : ℕ → ℝ} {V : Filter Light.Index} {x Ω : H}
    {P Q R S L U W : VonNeumannAlgebra H}

theorem split (v : Vacuum x) (g : Vacuum Ω) (ht : (spatialGain Ω).test W)
    (h : P ≤ Q) (h' : Q ≤ R) (h'' : R ≤ S) (hs : Apart S W) (hu : Apart U W)
    (hl : L ≤ U) (hr : R.commutant ≤ join U W) (he : S ≤ UniqueCFT.Entropy.PulseWord.Algebra.cap L W) :
    chargeAt x P S W ≤ chargeAt x P Q W + chargeAt x Q R W + chargeAt x L U W := by
  have hc : UniqueCFT.Entropy.PulseWord.Algebra.cap U W ≤ R := by
    simpa only [UniqueCFT.Entropy.PulseWord.Algebra.cap,VonNeumannAlgebra.commutant_commutant] using anti hr
  refine (chargeAt_subadditive v.unit hs (h.trans h') h'').trans (add_le_add
    (chargeAt_subadditive v.unit (hs.mono h'' le_rfl) h h') ?_)
  exact (chargeAt_le_of_interval v.unit hc he (hs.mono h'' le_rfl) (cap_apart L W)).trans
    (dual_test v g hl hu ht)

variable {D B K F J Y : Set ℂ}

local notation "𝓜" => planeNet G.net

theorem split_edge (m : Seamless 𝓜) (hb : IsOpen B) (hy : IsOpen Y)
    (hs : Seam 𝓜 (frontier Y)) :
    𝓜 B ≤ join (𝓜 (B \ closure Y)) (𝓜 Y) := by
  rw [← union_net m (hb.sdiff isClosed_closure) hy,hs.unbounded m hb]
  refine m.planar.isotone fun z hz => ?_
  by_cases he : z ∈ closure Y
  · exact .inr (interior_subset (by_contra fun h => hz.2 ⟨he,h⟩))
  exact .inl ⟨hz.1,he⟩

theorem two_frames (q : Lower.Source G τ V) (v : Vacuum x) (g : Vacuum G.vacuum)
    (ht : (spatialGain G.vacuum).test (𝓜 Y))
    (hd : IsOpen D) (hb : IsOpen B) (hf : IsOpen F) (hj : IsOpen J) (hk : IsOpen K)
    (hy : IsOpen Y) (hr : Seam 𝓜 (frontier F)) (hs : Seam 𝓜 (frontier J))
    (he : Seam 𝓜 (frontier Y)) (h₁ : Y ⊆ F) (h₂ : F ⊆ J) (h₃ : J ⊆ K)
    (h₄ : Disjoint D Y) (h₅ : Disjoint D B)
    (h₆ : Bornology.IsBounded J) (h₇ : (B ∩ K).Nonempty) (h₈ : Push D J (B ∩ K)) :
    frameCharge x 𝓜 D F Y ≤
      chargeAt x (𝓜 (D ∩ F)) (𝓜 (D ∩ J)) (𝓜 Y) + frameCharge x 𝓜 D J Y +
      chargeAt x (𝓜 ((B ∩ F) \ closure Y)) (𝓜 ((B ∩ K) \ closure Y)) (𝓜 Y) := by
  have m : Seamless 𝓜 := ⟨q.planar,q.circles⟩
  have ht' := separate_frame m hd hf hr
  have ha : Apart (𝓜 F).commutant (𝓜 Y) := anti (q.planar.isotone h₁)
  have hw := ((q.planar.locality h₄).mono (q.planar.isotone
    (show D ∩ F ⊆ D from inter_subset_left)) le_rfl).join_left ha
  refine split v g ht (q.planar.isotone (inter_subset_inter_right _ h₂)) (le_join_left _ _)
    (join_le.mpr ⟨(q.planar.isotone inter_subset_left).trans ht',
      (anti (q.planar.isotone h₂)).trans (le_join_right _ _)⟩) hw
    (q.planar.locality (Set.disjoint_left.mpr fun _ hx h => hx.2 (subset_closure h)))
    (q.planar.isotone (fun _ h => ⟨⟨h.1.1,h₃ (h₂ h.1.2)⟩,h.2⟩))
    ?_ ?_
  · have h := join_le.mpr ⟨separate_frame m hd hj hs,le_join_right _ _⟩
    exact (anti h).trans ((h₈.outer q hd h₆ (hb.inter hk) h₇).trans
      (split_edge m (hb.inter hk) hy he))
  have hu := q.planar.locality (h₅.mono inter_subset_left
    (sdiff_subset.trans inter_subset_left) : Disjoint (D ∩ F) ((B ∩ F) \ closure Y))
  have hp : Apart (𝓜 F).commutant (𝓜 ((B ∩ F) \ closure Y)) :=
    anti (q.planar.isotone (sdiff_subset.trans inter_subset_right))
  exact (hu.join_left hp).join_right hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end
