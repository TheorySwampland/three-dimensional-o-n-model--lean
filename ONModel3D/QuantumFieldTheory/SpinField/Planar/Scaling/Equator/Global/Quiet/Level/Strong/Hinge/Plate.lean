module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Increasing

/-! The moving chord in a fixed box. The overlap with the final cap
is increasing. The part moving in the other direction is covered by a
single remote set, except in the two small endpoint balls. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Hinge

open Set
open Strong.Opening
open Refined.Cell (Seam)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Isolated (planeNet_openLimit)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {x : H} {G : Ground H} {D P F Y A B U X R : Set ℂ}

local notation "𝓜" => planeNet G.net

open Loop.Time

variable {τ : ℕ → ℝ} {V : Filter Light.Index}

theorem restrict_box (q : Lower.Source G τ V) (v : Vacuum x)
    (hd : IsOpen D) (hf : IsOpen F) (hF : F.Nonempty) (hu : IsOpen U)
    (hs : Seam 𝓜 (frontier U)) (hb : Bornology.IsBounded U)
    (hi : closure U ⊆ F) (hy : Disjoint D Y) (hz : Y ⊆ U) :
    frameCharge x 𝓜 D F Y ≤
      chargeAt x (𝓜 (D ∩ U)) (join (𝓜 (D ∩ U)) (𝓜 (exterior U))) (𝓜 Y) := by
  have hU : U ⊆ F := subset_closure.trans hi
  have he : (𝓜 F).commutant ≤ 𝓜 (exterior U) := by
    have hh := anti (q.outer hb hf hF hi)
    rw [VonNeumannAlgebra.commutant_commutant] at hh
    exact hh
  have hh := divide_out ⟨q.planar,q.circles⟩ (hd.inter hf) hu hs
  rw [inter_assoc,inter_eq_self_of_subset_right hU] at hh
  exact chargeAt_le_of_interval v.unit (q.planar.isotone (inter_subset_inter_right _ hU))
    (join_le.mpr ⟨hh,he.trans (le_join_right _ _)⟩)
    (q.planar.locality (hy.mono_left inter_subset_left))
    ((q.planar.locality (hy.mono_left inter_subset_left)).join_left
      (q.planar.locality ((outside_disjoint U).mono_right hz)))

variable {E : ℝ → Set ℂ} {u σ c C : ℝ}

def reserveSet (E : ℝ → Set ℂ) (U A B : Set ℂ) :=
  exterior U ∪ (((E (-12) \ closure (E 12)) ∩ exterior A) ∩ exterior B)

def given (M : Set ℂ → VonNeumannAlgebra H) (E : ℝ → Set ℂ) (u : ℝ) :=
  M (E u ∩ E 12)

theorem cover_retained (m : Seamless 𝓜) (hi : IsOpen (E u)) (hf : IsOpen (E 12))
    (hs : Seam 𝓜 (frontier (E 12))) (he : E u ⊆ E (-12) ∪ E 12) :
    join (𝓜 (retained (E u) (E 12) A B)) (𝓜 (exterior U)) ≤
      join (given 𝓜 E u) (𝓜 (reserveSet E U A B)) := by
  refine join_le.mpr ⟨(divide m (retained_open hi hf) hf hs).trans
    (join_mono (m.planar.isotone ?_) (m.planar.isotone ?_)),
      (m.planar.isotone subset_union_left).trans (le_join_right _ _)⟩
  · exact inter_subset_inter_left _ inter_subset_left
  rintro z ⟨⟨hz,hz'⟩,hn⟩
  have hu : z ∉ E 12 := fun h => hn (subset_closure h)
  obtain ⟨ha,hb⟩ := hz'.resolve_left hu
  exact .inr ⟨⟨⟨(he hz).resolve_right hu,hn⟩,ha⟩,hb⟩

variable [TopologicalSpace.SeparableSpace H]

theorem displayed_charge (m : Seamless 𝓜) (v : Vacuum x) (g : Vacuum G.vacuum)
    (hc : ∀ W, IsOpen W → Set.Nonempty W → Cyclic (𝓜 W) G.vacuum)
    (h : Increasing x (given 𝓜 E) (𝓜 (reserveSet E U A B)) C)
    (hu : u ∈ zone) (hσ : σ ∈ Icc (0:ℝ) 1) (hf : IsOpen (E 12))
    (hs : Seam 𝓜 (frontier (E 12))) (he : E u ⊆ E (-12) ∪ E 12)
    (p : Isolated 𝓜 (E u) F A B (exterior U) Y)
    (r : Isolated 𝓜 (E u) R B A (exterior U) Y)
    (ho : IsOpen Y) (hy : Disjoint (E u) Y) (hx : Y ⊆ U) (hz : Y ⊆ E (u+σ) ∩ E 12)
    (h₀ : 0 ≤ c)
    (h₁ : frameCharge x 𝓜 (exterior (E u)) F (E u ∩ F ∩ A) ≤ ENNReal.ofReal c)
    (h₂ : frameCharge x 𝓜 (exterior (E u)) R (E u ∩ R ∩ B) ≤ ENNReal.ofReal c) :
    chargeAt x (𝓜 (E u)) (join (𝓜 (E u)) (𝓜 (exterior U))) (𝓜 Y) ≤
      ENNReal.ofReal (reading x (given 𝓜 E) (𝓜 (reserveSet E U A B)) (u+σ) -
        reading x (given 𝓜 E) (𝓜 (reserveSet E U A B)) u + 2*c) := by
  have hP : given 𝓜 E u ≤ 𝓜 (retained (E u) (E 12) A B) :=
    m.planar.isotone (fun _ hz => ⟨hz.1,.inl hz.2⟩)
  have h' := h.forward v hu hσ (open_matrix m.planar (planeNet_openLimit _) ho) hP
    (cover_retained m p.side hf hs he) (m.planar.locality (hy.mono_left inter_subset_left))
    (m.planar.isotone hz)
  have hn := sub_nonneg.mpr (h.monotone v.unit (show u ≤ u+σ from le_add_of_nonneg_right hσ.1))
  rw [two_mul,ENNReal.ofReal_add hn (add_nonneg h₀ h₀),ENNReal.ofReal_add h₀ h₀]
  exact (residual m v g hc p r hf hs ho hy ((outside_disjoint U).mono_right hx)).trans
    (add_le_add h' (add_le_add h₁ h₂))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Hinge
end
