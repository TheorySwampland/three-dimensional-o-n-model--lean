module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Path.Boundary

/-! The real actions on the opposite edges of the strip are intertwined
by modular conjugation in the physical space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Path

open Critical QFTInfra.Foundation Filter MeasureTheory Set
open Projection (Inside)
open Chart (domain hyper polar face Image Admissible)
open Tube (Windows kernel slot wave centre)
open scoped Real ContDiff Topology
open QFTInfra.WightmanAxiom Complex
open Projection.Inversion (window region)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open scoped ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}
    (hr : A.IsRegular) (ha : ∀ i, A.adjoint i = i) (hw : A.Represents W)
    (hW : IsWightmanMultiplet W) {n : ℕ} {l : Fin n → Fin 2} {s t r : ℝ}
    {z : ℂ} {f g : Fin n → RealTest} {v : E}

theorem inverted (Δ : ℝ) (l : Fin n → Fin 2) (he : ∀ i, Image false t (f i) (g i))
    (hg : ∀ i, Inside region (g i)) :
    Inverted Δ (reading l g) (reading l fun i =>
      window false Δ (hg i) fun y hy => ((he i).spacelike y hy).ne) := by
  have hh (u : Fin n → RealTest) :
      reading l u = (List.ofFn id).map fun i : Fin n => (l i,u i) := by
    rw [List.map_ofFn]
    rfl
  rw [Inverted,hh,hh,List.forall₂_map_left_iff,List.forall₂_map_right_iff,List.forall₂_same]
  exact fun i _ => ⟨rfl,hg i,(he i).spacelike,rfl⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : E →ₗᵢ[ℂ] H} {M : Conjugation H} {Δ : ℝ} {F G : ℂ → E}

def Follows (Δ s : ℝ) (l : Fin n → Fin 2) (h : Windows f) (F : ℂ → E) : Prop :=
  ∀ z ∈ Tube.band, Carries hr ha hw l (kernel s (weights Δ s h) z) (F z)

include hW in
theorem real_boundary (hs : 0 < s) (h : Admissible f)
    (hm : ∀ {v w}, Inverted Δ v w → M.act (J (value (unit Δ hs A) v)) = J (value (unit Δ hs A) w))
    (hF : Follows hr ha hw Δ s l h.toWindows F) (hG : Follows hr ha hw Δ s l (h.windows Δ) G)
    (r : ℝ) (hr' : r < 0) : M.act (J (F r)) = J (G (r + π * I)) := by
  have ht := Real.exp_pos r
  choose g hg using fun i => Chart.exists_test (b := false) ht.ne'
    (Chart.hyper_injective ht.ne').injOn (Chart.inside h.toWindows i)
  have hi := h.in_region hr'.le hg
  have he := edge hr ha hw hW Δ hs h.toWindows ht.ne' hg (Chart.point_real r)
    (hF _ (by simp [Tube.band,hr'.le,Real.pi_pos.le]))
  have he' := edge hr ha hw hW Δ hs (h.windows Δ) (neg_ne_zero.mpr ht.ne')
    (fun i => (hg i).mirror Δ (Chart.inside h.toWindows i) (hi i)) (Chart.point_top r)
    (hG _ (by simp [Tube.band,hr'.le,Real.pi_pos.le]))
  have hx := hm (inverted Δ l hg hi)
  rw [← he,← he',abs_neg,abs_of_pos ht,map_smul J,map_smul J,map_smulₛₗ M.act,map_pow,conj_ofReal] at hx
  exact smul_right_injective H (pow_ne_zero n (ofReal_ne_zero.mpr ht.ne')) hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Path
