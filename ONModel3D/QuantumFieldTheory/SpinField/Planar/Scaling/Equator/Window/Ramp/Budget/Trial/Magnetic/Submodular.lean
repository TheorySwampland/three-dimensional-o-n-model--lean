module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Record
import Mathlib.Tactic.Linarith

/-! # Strong subadditivity with active magnetic observations

For a pair of finite records, use the union of their labels as the
common experiment. Restricting the variational tests to that union
avoids any absolute continuity requirement on exterior spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

open UniqueCFT.Entropy

variable {ν : Channel.State} {U : Finset Site} {F G : Finset Entry}

def agrees (G : Finset Entry) : Agreement Entry Sample :=
  fun i p q => i ∈ G → same i p q

theorem agrees_uses {f : Sample → ℝ} :
    Uses (agrees G) F f ↔ Uses same (F ∩ G) f := by
  constructor
  · exact fun h p q he => h p q fun i hi hg => he i (mem_inter.mpr ⟨hi,hg⟩)
  · exact fun h p q he => h p q fun i hi =>
      he i (mem_inter.mp hi).1 (mem_inter.mp hi).2

theorem independent_agrees (G : Finset Entry) : Dual.Independent (agrees G) base := by
  intro i
  obtain ⟨Ω,inst,⟨w⟩⟩ := independent i
  exact ⟨Ω,inst,⟨⟨w.ρ,w.put,w.fresh,fun x z j hj _ => w.fixed x z j hj,
    fun x y z j hj hg => w.matchAt x y z j (hj.imp_right fun h => h hg)⟩⟩⟩

theorem bounded (X : ℝ) (hν : ResamplesWindow betaChi U ν) (hg : Inside U G) :
    Dual.Bounded (agrees G) base (law ν X G.toRight) := by
  intro F
  have hs : F ∩ G ⊆ G := inter_subset_right
  have h := score_density X hν (hg.mono hs) (sub_right hs)
  refine ⟨∫ p, score ν X U (F ∩ G) p ∂law ν X G.toRight,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  exact h.bound u (agrees_uses.mp hu)

theorem cost_agrees (ν : Channel.State) (X : ℝ) (hf : F ⊆ G) :
    cost (agrees G) base (law ν X G.toRight) F =
      cost same base (law ν X F.toRight) F := by
  rw [← cost_eq ν X (sub_right hf)]
  apply congrArg sSup
  ext r
  simp only [values,Set.mem_ofPred_eq,agrees_uses,inter_eq_left.mpr hf]

theorem submodular_on (hν : ResamplesWindow betaChi U ν) (X : ℝ)
    (hf : Inside U F) (hg : Inside U G) :
    H ν X (F ∩ G) + H ν X (F ∪ G) ≤ H ν X F + H ν X G := by
  have hs := (independent_agrees (F ∪ G)).submodular (bounded X hν (hf.union hg)) F G
  have h₁ : F ⊆ F ∪ G := subset_union_left
  have h₂ : G ⊆ F ∪ G := subset_union_right
  have h₃ : F ∩ G ⊆ F ∪ G := inter_subset_left.trans h₁
  dsimp only at hs
  rw [cost_agrees ν X h₃,cost_agrees ν X (Subset.refl (F ∪ G)),
    cost_agrees ν X h₁,cost_agrees ν X h₂] at hs
  have he := sum_union_inter (s₁ := F) (s₂ := G) (f := charge ν X)
  unfold H
  linarith only [hs,he]

theorem submodular (hν : ResamplesWindow betaChi U ν) (X : ℝ) :
    Submodular (localH ν X U) := by
  intro F G
  have hi : restrict U (F ∩ G) = restrict U F ∩ restrict U G := by
    ext i
    simp only [restrict,mem_filter,mem_inter]
    tauto
  have hu : restrict U (F ∪ G) = restrict U F ∪ restrict U G := by
    ext i
    simp only [restrict,mem_filter,mem_union]
    tauto
  simp only [localH,hi,hu]
  exact submodular_on hν X (inside_restrict U F) (inside_restrict U G)

theorem submodular_free (hν : IsFreeBoundaryState betaChi ν) (X : ℝ) :
    Submodular (H ν X) := by
  intro F G
  let U := (F ∪ G).biUnion support
  have h : Inside U (F ∪ G) := fun i hi _ hx => mem_biUnion.mpr ⟨i,hi,hx⟩
  exact submodular_on (resamplesWindow_of_gibbs (free_isGibbs hν) U) X
    (h.mono subset_union_left) (h.mono subset_union_right)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
